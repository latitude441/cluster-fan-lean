/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1hom
public import Library.Steps.P1rel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1INTB

open F1 F16 FUSS P1OF

/-- An integral block basis (Proposition 7.2) for one family `(κ, ρ, Fam)`. -/
def INTBAS {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  ∃ β : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FussVtx B) → ℚ,
    (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) (S : Finset (FussVtx B)), Fam C → ∃ k : ℤ, β C u S = (k : ℚ)) ∧
    (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u u' : W), Fam C → u⁻¹ * u' ∈ P1C53B.WF cs κ (Dset κ m ρ C) → β C u = β C u') ∧
    (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) (S : Finset (FussVtx B)), Fam C →
      β C u S - P1HOM.aB cs κ m ρ C u S ≠ 0 → S ∈ P1HOM.facBefore κ ρ Fam C) ∧
    (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), Fam C → P1HOM.bdCh cs κ m ρ (β C u) = 0) ∧
    (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u w : W), Fam C →
      P1HOM.actCh cs w (β C u) = (-1 : ℚ) ^ cs.length w • β C (w * u)) ∧
    (∀ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℤ),
      (∀ p ∈ s, Fam p.1) →
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ (p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ P1C53B.WF cs κ (Dset κ m ρ p.1))) →
      ∑ p ∈ s, (x p : ℚ) • β p.1 p.2 = 0 → ∀ p ∈ s, x p = 0) ∧
    (∀ z : Finset (FussVtx B) → ℚ, P1HOM.IsTopCyc cs κ m ρ Fam z → (∀ S, ∃ k : ℤ, z S = (k : ℚ)) →
      ∃ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℤ),
        (∀ p ∈ s, Fam p.1) ∧ z = ∑ p ∈ s, (x p : ℚ) • β p.1 p.2)

/-- Proposition 7.2 and Theorem 1.4 (first sentence) for irreducible `W`, both complexes. -/
def UNIT_P1INTB : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      INTBAS cs χ m ρ (IsCl χ m) ∧ INTBAS cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)

end P1INTB

namespace HXP1INTBAux

open scoped BigOperators

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section FilteredBasis

variable {I V K G : Type} [Fintype I] [DecidableEq I] [LinearOrder K]
  [AddCommGroup V] [Module ℚ V]

private def integralScalars : AddSubgroup ℚ := (Int.castAddHom ℚ).range

private theorem mem_integralScalars (q : ℚ) :
    q ∈ integralScalars ↔ ∃ n : ℤ, (n : ℚ) = q := Iff.rfl

private def combination (b : I → V) : (I → ℚ) →ₗ[ℚ] V where
  toFun x := ∑ i, x i • b i
  map_add' x y := by
    change (∑ i, (x i + y i) • b i) = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ i, (c * x i) • b i) = c • ∑ i, x i • b i
    rw [Finset.smul_sum]
    simp only [mul_smul]

private theorem combination_apply (b : I → V) (x : I → ℚ) :
    combination b x = ∑ i, x i • b i := rfl

private theorem combination_range (b : I → V) :
    LinearMap.range (combination b) = Submodule.span ℚ (Set.range b) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    rw [combination_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

private theorem combination_in_lattice (L : AddSubgroup V) (b : I → V) (x : I → ℚ)
    (hx : ∀ i, x i ∈ integralScalars) (hb : ∀ i, x i ≠ 0 → b i ∈ L) :
    combination b x ∈ L := by
  rw [combination_apply]
  apply L.sum_mem
  intro i _
  by_cases h : x i = 0
  · simp [h]
  · obtain ⟨n, hn⟩ := (mem_integralScalars _).mp (hx i)
    rw [← hn, Int.cast_smul_eq_zsmul ℚ]
    exact L.zsmul_mem (hb i h) n

private theorem combination_permute (b : I → V) (e : I ≃ I) (a : V →ₗ[ℚ] V)
    (h : ∀ i, a (b i) = b (e i)) (x : I → ℚ) :
    a (combination b x) = combination b (x ∘ e.symm) := by
  simp only [combination_apply, map_sum, map_smul, h, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ (fun i => by simp)

private theorem last_coefficient (rank : I → K) (read : I → V →ₗ[ℚ] ℚ) (b : I → V)
    (htri : ∀ i j, ¬ rank i < rank j → read i (b j) = if i = j then 1 else 0)
    (x : I → ℚ) (i : I) (hx : ∀ j, rank i < rank j → x j = 0) :
    read i (combination b x) = x i := by
  simp only [combination_apply, map_sum, map_smul]
  rw [Finset.sum_eq_single i]
  · simp [htri i i (lt_irrefl _)]
  · intro j _ hj
    by_cases hij : rank i < rank j
    · simp [hx j hij]
    · simp [htri i j hij, Ne.symm hj]
  · simp

private theorem lower_coefficients (rank : I → K) (read : I → V →ₗ[ℚ] ℚ) (b : I → V)
    (htri : ∀ i j, ¬ rank i < rank j → read i (b j) = if i = j then 1 else 0)
    (x : I → ℚ) (k : K) (hx : ∀ i, ¬ rank i < k → read i (combination b x) = 0) :
    ∀ i, ¬ rank i < k → x i = 0 := by
  intro i hi
  by_contra hn
  let s := Finset.univ.filter (fun j => x j ≠ 0)
  have hs (j : I) : j ∈ s ↔ x j ≠ 0 := by simp [s]
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s rank ⟨i, (hs i).mpr hn⟩
  have hlast := last_coefficient rank read b htri x j (fun l hlt =>
    not_ne_iff.mp (fun hl => (not_lt_of_ge (hmax l ((hs l).mpr hl))) hlt))
  exact (hs j).mp hj (hlast.symm.trans (hx j
    (not_lt_of_ge ((le_of_not_gt hi).trans (hmax i ((hs i).mpr hn))))))

private theorem integral_coefficients (rank : I → K) (read : I → V →ₗ[ℚ] ℚ) (b : I → V)
    (htri : ∀ i j, ¬ rank i < rank j → read i (b j) = if i = j then 1 else 0)
    (L : AddSubgroup V) (hread : ∀ i z, z ∈ L → read i z ∈ integralScalars)
    (x : I → ℚ) (hb : ∀ i, x i ≠ 0 → b i ∈ L) (hx : combination b x ∈ L) :
    ∀ i, x i ∈ integralScalars := by
  classical
  intro i
  by_contra hi
  let s := Finset.univ.filter (fun j => x j ∉ integralScalars)
  have hs (j : I) : j ∈ s ↔ x j ∉ integralScalars := by simp [s]
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s rank ⟨i, (hs i).mpr hi⟩
  let y (l : I) := if x l ∈ integralScalars then x l else 0
  have hy : combination b y ∈ L := combination_in_lattice L b y (by
    intro l
    by_cases hl : x l ∈ integralScalars <;> simp [y, hl, integralScalars.zero_mem]) (by
    intro l hl
    apply hb l
    intro hz
    exact hl (by simp [y, hz]))
  have hd : combination b (x - y) ∈ L := by
    rw [map_sub]
    exact L.sub_mem hx hy
  have hlast := last_coefficient rank read b htri (x - y) j (by
    intro l hl
    have hxl : x l ∈ integralScalars := by
      by_contra hnl
      exact (not_lt_of_ge (hmax l ((hs l).mpr hnl))) hl
    simp [y, hxl])
  have h := hread j _ hd
  rw [hlast] at h
  simp [y, (hs j).mp hj] at h

private theorem combination_below (rank : I → K) (space : K → Submodule ℚ V)
    (b : I → V) (x : I → ℚ) (k : K)
    (hx : ∀ j, ¬ rank j < k → x j = 0) (hb : ∀ j, rank j < k → b j ∈ space k) :
    combination b x ∈ space k := by
  rw [combination_apply]
  apply Submodule.sum_mem
  intro j _
  by_cases h : rank j < k
  · exact Submodule.smul_mem _ _ (hb j h)
  · simp [hx j h]

/-- An integral lift has a unique representative with its earlier coordinates in `[0,1)`. -/
private theorem normalized_lift (rank : I → K) (read : I → V →ₗ[ℚ] ℚ) (b : I → V)
    (htri : ∀ i j, ¬ rank i < rank j → read i (b j) = if i = j then 1 else 0)
    (L : AddSubgroup V) (hread : ∀ i z, z ∈ L → read i z ∈ integralScalars)
    (k : K) (hb : ∀ j, rank j < k → b j ∈ L) (v : V)
    (hlift : ∃ x : I → ℚ, (∀ j, ¬ rank j < k → x j = 0) ∧ v + combination b x ∈ L) :
    ∃! z, z ∈ L ∧ ∃ x : I → ℚ, (∀ j, ¬ rank j < k → x j = 0) ∧
      (∀ j, 0 ≤ x j ∧ x j < 1) ∧ z = v + combination b x := by
  obtain ⟨x, hx, hvx⟩ := hlift
  let y (j : I) : ℚ := (⌊x j⌋ : ℤ)
  have hy : combination b y ∈ L := combination_in_lattice L b y
    (fun j => (mem_integralScalars _).mpr ⟨⌊x j⌋, rfl⟩) (by
      intro j hj
      apply hb j
      by_contra h
      exact hj (by simp [y, hx j h]))
  let z := v + combination b (x - y)
  have hz : z ∈ L := by
    change v + combination b (x - y) ∈ L
    rw [map_sub, ← add_sub_assoc]
    exact L.sub_mem hvx hy
  have hsupport (j : I) (hj : ¬ rank j < k) : (x - y) j = 0 := by
    simp [y, hx j hj]
  have hwindow (j : I) : 0 ≤ (x - y) j ∧ (x - y) j < 1 := by
    change 0 ≤ x j - (⌊x j⌋ : ℚ) ∧ x j - (⌊x j⌋ : ℚ) < 1
    have hlo := Int.floor_le (x j)
    have hhi := Int.lt_floor_add_one (x j)
    constructor <;> linarith
  refine ⟨z, ⟨hz, x - y, hsupport, hwindow, rfl⟩, ?_⟩
  rintro z' ⟨hz', t, ht, htwindow, rfl⟩
  let d := t - (x - y)
  have hzd : combination b d ∈ L := by
    have h := L.sub_mem hz' hz
    change v + combination b t - (v + combination b (x - y)) ∈ L at h
    rw [show v + combination b t - (v + combination b (x - y)) =
      combination b t - combination b (x - y) by abel] at h
    simpa only [d, map_sub] using h
  have hdi := integral_coefficients rank read b htri L hread d (by
    intro j hj
    apply hb j
    by_contra h
    exact hj (by simp [d, ht j h, hsupport j h])) hzd
  have hte : t = x - y := by
    funext j
    obtain ⟨n, hn⟩ := (mem_integralScalars _).mp (hdi j)
    change (n : ℚ) = t j - (x - y) j at hn
    have hlo := (htwindow j).1
    have hhi := (htwindow j).2
    have hklo := (hwindow j).1
    have hkhi := (hwindow j).2
    have h₁ : (-1 : ℚ) < (n : ℚ) := by linarith
    have h₂ : (n : ℚ) < 1 := by linarith
    have h₁' : (-1 : ℤ) < n := by exact_mod_cast h₁
    have h₂' : n < (1 : ℤ) := by exact_mod_cast h₂
    have hn0 : n = 0 := by omega
    exact sub_eq_zero.mp (hn.symm.trans (by simp [hn0]))
  rw [hte]

/-- Replace the rational basis one level at a time, retaining the lower filtration. -/
private theorem integral_filtered_basis (rank : I → K) (read : I → V →ₗ[ℚ] ℚ)
    (space : K → Submodule ℚ V) (L : AddSubgroup V) (q : I → V)
    (perm : G → I ≃ I) (action : G → V →ₗ[ℚ] V)
    (hperm : ∀ w i, rank (perm w i) = rank i)
    (hactL : ∀ w z, z ∈ L → action w z ∈ L)
    (hqact : ∀ w i, action w (q i) = q (perm w i))
    (hreadL : ∀ i z, z ∈ L → read i z ∈ integralScalars)
    (hreadS : ∀ i k z, z ∈ space k → ¬ rank i < k → read i z = 0)
    (hmono : Monotone space) (hqbelow : ∀ i k, rank i < k → q i ∈ space k)
    (hqtri : ∀ i j, ¬ rank i < rank j → read i (q j) = if i = j then 1 else 0)
    (lift : ∀ i, ∃ z, z ∈ L ∧ z ∈ Submodule.span ℚ (Set.range q) ∧ z - q i ∈ space (rank i)) :
    ∃ b : I → V, (∀ i, b i ∈ L) ∧ (∀ i, b i - q i ∈ space (rank i)) ∧
      (∀ w i, action w (b i) = b (perm w i)) ∧
      Submodule.span ℚ (Set.range b) = Submodule.span ℚ (Set.range q) ∧
      (∀ i j, ¬ rank i < rank j → read i (b j) = if i = j then 1 else 0) := by
  classical
  let stable (b : I → V) := ∀ w i, action w (b i) = b (perm w i)
  let triangular (b : I → V) := ∀ i, b i - q i ∈ space (rank i)
  let spanEq (b : I → V) := Submodule.span ℚ (Set.range b) = Submodule.span ℚ (Set.range q)
  have diag (b : I → V) (hb : triangular b) (i j : I) (h : ¬ rank i < rank j) :
      read i (b j) = if i = j then 1 else 0 := by
    have hz := hreadS i (rank j) _ (hb j) h
    rw [map_sub, sub_eq_zero] at hz
    exact hz.trans (hqtri i j h)
  have run (s : Finset K) :
      (∀ i j, rank i ∈ s → rank j < rank i → rank j ∈ s) →
      ∃ b : I → V, stable b ∧ triangular b ∧ spanEq b ∧ ∀ i, rank i ∈ s → b i ∈ L := by
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs
      by_cases hne : s.Nonempty
      · obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image s id hne
        obtain ⟨b, hact, hb, hspan, hint⟩ := ih (s.erase k) (Finset.erase_ssubset hk) (by
          intro i j hi hj
          exact Finset.mem_erase.mpr ⟨fun he => (not_lt_of_ge
            (hmax _ (Finset.mem_of_mem_erase hi))) (he ▸ hj),
            hs i j (Finset.mem_of_mem_erase hi) hj⟩)
        let good (i : I) (z : V) := z ∈ L ∧ ∃ x : I → ℚ,
          (∀ j, ¬ rank j < k → x j = 0) ∧ (∀ j, 0 ≤ x j ∧ x j < 1) ∧
            z = b i + combination b x
        have hg (i : I) (hi : rank i = k) : ∃! z, good i z := by
          refine normalized_lift rank read b (diag b hb) L hreadL k ?_ (b i) ?_
          · intro j hj
            exact hint j (Finset.mem_erase.mpr ⟨hj.ne, hs i j (hi.symm ▸ hk) (hi.symm ▸ hj)⟩)
          · obtain ⟨z, hzL, hzspan, hz⟩ := lift i
            have hsub : z - b i ∈ space (rank i) := by
              have h := (space (rank i)).sub_mem hz (hb i)
              convert h using 1
              abel
            have hzmem : z - b i ∈ LinearMap.range (combination b) := by
              rw [combination_range]
              have hm : z ∈ Submodule.span ℚ (Set.range b) := hspan.symm ▸ hzspan
              exact Submodule.sub_mem _ hm (Submodule.subset_span ⟨i, rfl⟩)
            obtain ⟨x, hx⟩ := hzmem
            have hxzero := lower_coefficients rank read b (diag b hb) x k (by
              intro j hj
              rw [hx]
              exact hreadS j k _ (hi ▸ hsub) hj)
            refine ⟨x, hxzero, ?_⟩
            rw [hx, show b i + (z - b i) = z by abel]
            exact hzL
        let b' (i : I) : V := if hi : rank i = k then (hg i hi).exists.choose else b i
        have hgood (i : I) (hi : rank i = k) : good i (b' i) := by
          simpa only [b', dite_eq_left hi] using (hg i hi).exists.choose_spec
        have hunchanged (j : I) (hj : rank j < k) : b' j = b j := dite_eq_right hj.ne
        have replace (i : I) (hi : rank i = k) :
            ∃ x : I → ℚ, (∀ j, ¬ rank j < k → x j = 0) ∧ b' i = b i + combination b x := by
          obtain ⟨_, x, hx, _, he⟩ := hgood i hi
          exact ⟨x, hx, he⟩
        have hspan' : Submodule.span ℚ (Set.range b') = Submodule.span ℚ (Set.range b) := by
          apply le_antisymm
          · apply Submodule.span_le.mpr
            rintro _ ⟨i, rfl⟩
            by_cases hi : rank i = k
            · obtain ⟨x, _, he⟩ := replace i hi
              rw [he, combination_apply]
              exact Submodule.add_mem _ (Submodule.subset_span ⟨i, rfl⟩)
                (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
            · rw [show b' i = b i from dite_eq_right hi]
              exact Submodule.subset_span ⟨i, rfl⟩
          · apply Submodule.span_le.mpr
            rintro _ ⟨i, rfl⟩
            by_cases hi : rank i = k
            · obtain ⟨x, hx, he⟩ := replace i hi
              have hc : combination b x ∈ Submodule.span ℚ (Set.range b') := by
                rw [combination_apply]
                apply Submodule.sum_mem
                intro j _
                by_cases hj : rank j < k
                · rw [← hunchanged j hj]
                  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
                · simp [hx j hj]
              have hmem : b' i ∈ Submodule.span ℚ (Set.range b') :=
                Submodule.subset_span (Set.mem_range_self i)
              have h := Submodule.sub_mem _ hmem hc
              rwa [he, add_sub_cancel_right] at h
            · rw [← show b' i = b i from dite_eq_right hi]
              exact Submodule.subset_span ⟨i, rfl⟩
        refine ⟨b', ?_, ?_, hspan'.trans hspan, ?_⟩
        · intro w i
          by_cases hi : rank i = k
          · have hwi : rank (perm w i) = k := (hperm w i).trans hi
            obtain ⟨hz, x, hx, hr, he⟩ := hgood i hi
            have htarget : good (perm w i) (action w (b' i)) := by
              refine ⟨hactL w _ hz, x ∘ (perm w).symm, ?_, fun j => hr _, ?_⟩
              · intro j hj
                apply hx
                intro hj'
                apply hj
                have hh := hperm w ((perm w).symm j)
                rw [Equiv.apply_symm_apply] at hh
                exact hh.symm ▸ hj'
              · rw [he, map_add, hact w i, combination_permute b (perm w) (action w) (hact w)]
            obtain ⟨v, _, hv⟩ := hg (perm w i) hwi
            exact (hv _ htarget).trans (hv _ (hgood _ hwi)).symm
          · have hwi : rank (perm w i) ≠ k := fun h => hi ((hperm w i).symm.trans h)
            simpa only [b', dite_eq_right hi, dite_eq_right hwi] using hact w i
        · intro i
          by_cases hi : rank i = k
          · obtain ⟨x, hx, he⟩ := replace i hi
            have hc : combination b x ∈ space k := combination_below rank space b x k hx (by
              intro j hj
              have hd := hmono hj.le (hb j)
              have hh := (space k).add_mem hd (hqbelow j k hj)
              rwa [sub_add_cancel] at hh)
            rw [he]
            have h := (space (rank i)).add_mem (hb i) (hi.symm ▸ hc)
            convert h using 1
            abel
          · simpa only [b', dite_eq_right hi] using hb i
        · intro i hi
          by_cases he : rank i = k
          · exact (hgood i he).1
          · simpa only [b', dite_eq_right he] using hint i (Finset.mem_erase.mpr ⟨he, hi⟩)
      · exact ⟨q, hqact, fun i => by simp, rfl,
          fun i hi => (hne ⟨rank i, hi⟩).elim⟩
  obtain ⟨b, ha, hb, hs, hi⟩ := run (Finset.univ.image rank)
    (fun _ j _ _ => Finset.mem_image_of_mem rank (Finset.mem_univ j))
  exact ⟨b, fun i => hi i (Finset.mem_image_of_mem rank (Finset.mem_univ i)), hb, ha, hs, diag b hb⟩

end FilteredBasis

open Classical F1 F16 F16.Glue FUSS P1OF P1HOM P1REL

open private Admissible wf_one coset coset_mem pf_labels
  aB_support aB_on_facet aB_other_cluster later_facet_zero lexKey lexKey_iff
  sign_sq boundary from Library.Steps.P1hom
open private top_facet same_coset_test from Library.Steps.P1rel

private theorem combination_single {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℚ V] (b : I → V) (i : I) (x : ℚ) :
    combination b (Pi.single i x) = x • b i := by
  rw [combination_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

section Parking

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {κ : Bicolouring cs} {m : ℕ}

local notation "Label" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Chain" => Face → ℚ
local notation "ε" => fun w : W => (-1 : ℚ) ^ cs.length w

private theorem coset_eq_iff {D : Finset Label} {u v : W} :
    coset (κ := κ) D u = coset (κ := κ) D v ↔ u⁻¹ * v ∈ P1C53B.WF cs κ D := by
  classical
  constructor
  · intro h
    have hv : v ∈ coset (κ := κ) D v := coset_mem.mpr (by simpa using wf_one (κ := κ) D)
    exact coset_mem.mp (h.symm ▸ hv)
  · intro h
    ext z
    rw [coset_mem, coset_mem]
    exact same_coset_test h z

set_option maxHeartbeats 3500000 in
private theorem integral_basis_of_relative
    {ρ : (B →₀ ℝ) × ℕ → ℕ} {family : Finset ((B →₀ ℝ) × ℕ) → Prop}
    (hirr : IsIrreducible M) (hm : 1 ≤ m)
    (hρ : IsLabOrd cs κ m ρ) (hfam : Admissible (κ := κ) (m := m) ρ family)
    (hbas : BAS73 cs κ m ρ family) (hrel : REL713 cs κ m ρ family)
    (hexact : RED714 cs κ m ρ family) : P1INTB.INTBAS cs κ m ρ family := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  let Γ := (gammaP κ m).filter family
  have memΓ (C : Finset Label) : C ∈ Γ ↔ family C := by
    simp only [Γ, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨(hfam.1 C h).1, h⟩⟩
  let raw (C : Finset Label) (u : W) := (C, coset (κ := κ) (Dset κ m ρ C) u)
  let indices := (Γ.product (Finset.univ : Finset W)).image (fun p => raw p.1 p.2)
  let I := ↥indices
  letI : Fintype I := inferInstanceAs (Fintype ↥indices)
  let index (C : Finset Label) (u : W) (hC : family C) : I :=
    ⟨raw C u, Finset.mem_image.mpr ⟨(C, u), Finset.mem_product.mpr
      ⟨(memΓ C).mpr hC, Finset.mem_univ u⟩, rfl⟩⟩
  have raw_eq (C A : Finset Label) (u v : W) : raw C u = raw A v ↔
      C = A ∧ u⁻¹ * v ∈ P1C53B.WF cs κ (Dset κ m ρ C) := by
    constructor
    · intro h
      have he : C = A := congrArg Prod.fst h
      subst A
      exact ⟨rfl, coset_eq_iff.mp (congrArg Prod.snd h)⟩
    · rintro ⟨rfl, h⟩
      exact Prod.ext rfl (coset_eq_iff.mpr h)
  have reps (i : I) : ∃ u : W, family i.val.1 ∧ raw i.val.1 u = i.val := by
    obtain ⟨⟨C, u⟩, h, he⟩ := Finset.mem_image.mp i.property
    rw [← he]
    exact ⟨u, (memΓ C).mp (Finset.mem_product.mp h).1, rfl⟩
  let cluster (i : I) := i.val.1
  let sheet (i : I) := (reps i).choose
  have hiF (i : I) : family (cluster i) := (reps i).choose_spec.1
  have raw_rep (i : I) : raw (cluster i) (sheet i) = i.val := (reps i).choose_spec.2
  have index_rep (i : I) : index (cluster i) (sheet i) (hiF i) = i := Subtype.ext (raw_rep i)
  have index_eq (C : Finset Label) (u v : W) (hC : family C)
      (h : u⁻¹ * v ∈ P1C53B.WF cs κ (Dset κ m ρ C)) : index C u hC = index C v hC :=
    Subtype.ext ((raw_eq C C u v).mpr ⟨rfl, h⟩)
  let shift (w : W) (p : Finset Label × Finset W) := (p.1, p.2.image (w * ·))
  have shift_raw (w u : W) (C : Finset Label) :
      shift w (raw C u) = raw C (w * u) := by
    simp only [shift, raw, coset, Finset.image_image, mul_assoc]
    rfl
  let send (w : W) (i : I) : I :=
    ⟨shift w i.val, by
      rw [← raw_rep i, shift_raw]
      exact (index (cluster i) (w * sheet i) (hiF i)).property⟩
  have send_index (w : W) (C : Finset Label) (u : W) (hC : family C) :
      send w (index C u hC) = index C (w * u) hC := Subtype.ext (shift_raw w u C)
  have send_rep (w : W) (i : I) : send w i = index (cluster i) (w * sheet i) (hiF i) :=
    (congrArg (send w) (index_rep i)).symm.trans (send_index w _ _ (hiF i))
  have send_inv (w : W) (i : I) : send w⁻¹ (send w i) = i := by
    rw [send_rep w i, send_index w⁻¹ _ _ (hiF i), inv_mul_cancel_left, index_rep]
  let perm (w : W) : I ≃ I := ⟨send w, send w⁻¹, send_inv w,
    fun i => by simpa only [inv_inv] using send_inv w⁻¹ i⟩
  let grade (i : I) := lexKey ρ (cluster i)

  have corr_exists (C : Finset Label) (u : W) (hC : family C) :
      ∃ c, IsMinCorr cs κ m ρ family C u c := (hbas.1 C u hC).exists
  let c (C : Finset Label) (u : W) : Chain := if hC : family C then (corr_exists C u hC).choose else 0
  have hc (C : Finset Label) (u : W) (hC : family C) :
      IsMinCorr cs κ m ρ family C u (c C u) := by
    simpa only [c, dite_eq_left hC] using (corr_exists C u hC).choose_spec
  let a := aB cs κ m ρ
  let rational (C : Finset Label) (u : W) := a C u + c C u
  obtain ⟨hbd, haction, _, hspan⟩ := hbas.2.2 c hc
  have rational_eq (C : Finset Label) (u v : W) (hC : family C)
      (h : u⁻¹ * v ∈ P1C53B.WF cs κ (Dset κ m ρ C)) : rational C u = rational C v := by
    have ha : aB cs κ m ρ C u = aB cs κ m ρ C v := ((hrel C hC).2.2.1 u v).mpr h
    obtain ⟨x, _, hx⟩ := hbas.1 C u hC
    have hv : IsMinCorr cs κ m ρ family C u (c C v) := by
      simpa only [IsMinCorr, IsCorr, ha] using hc C v hC
    change a C u + c C u = a C v + c C v
    rw [show a C u = a C v from ha, (hx _ (hc C u hC)).trans (hx _ hv).symm]
  let q (i : I) := rational (cluster i) (sheet i)
  have q_index (C : Finset Label) (u : W) (hC : family C) :
      q (index C u hC) = rational C u := by
    let i := index C u hC
    have he : raw (cluster i) (sheet i) = raw C u := raw_rep i
    exact rational_eq C _ u hC ((raw_eq C C (sheet i) u).mp he).2

  let earlier (k : List ℕ) (S : Face) : Prop :=
    ∃ C u, family C ∧ lexKey ρ C < k ∧ S = pf κ C u
  let lower (k : List ℕ) : Submodule ℚ Chain :=
    { carrier := {z | ∀ S, ¬ earlier k S → z S = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := by
        intro x y hx hy S hS
        change x S + y S = 0
        rw [hx S hS, hy S hS, add_zero]
      smul_mem' := by
        intro r x hx S hS
        change r * x S = 0
        rw [hx S hS, mul_zero] }
  have lower_mono : Monotone lower := by
    intro k l hkl z hz S hS
    exact hz S (fun ⟨C, u, hC, hlt, h⟩ => hS ⟨C, u, hC, hlt.trans_le hkl, h⟩)
  have corr_lower (C : Finset Label) (u : W) (hC : family C) :
      c C u ∈ lower (lexKey ρ C) := by
    intro S hS
    by_contra hn
    obtain ⟨A, v, hA, hlt, he⟩ := (hc C u hC).1.1 S hn
    exact hS ⟨A, v, hA, lexKey_iff.mp hlt, he⟩
  have q_lower (i : I) (k : List ℕ) (hi : grade i < k) : q i ∈ lower k := by
    apply Submodule.add_mem
    · intro S hS
      by_contra hn
      obtain ⟨v, _, he⟩ := aB_support hn
      exact hS ⟨cluster i, v, hiF i, hi, he⟩
    · exact lower_mono hi.le (corr_lower _ _ (hiF i))
  let lattice : AddSubgroup Chain :=
    { carrier := {z | ∀ S, z S ∈ integralScalars}
      zero_mem' := fun _ => integralScalars.zero_mem
      add_mem' := fun hx hy S => integralScalars.add_mem (hx S) (hy S)
      neg_mem' := fun hx S => integralScalars.neg_mem (hx S) }
  have lattice_iff (z : Chain) : z ∈ lattice ↔ IsIntCh z := by
    constructor
    · intro hz S
      obtain ⟨n, hn⟩ := (mem_integralScalars _).mp (hz S)
      exact ⟨n, hn.symm⟩
    · intro hz S
      obtain ⟨n, hn⟩ := hz S
      exact (mem_integralScalars _).mpr ⟨n, hn.symm⟩
  -- The signed value at a representative facet reads the block's leading coefficient.
  let read (i : I) : Chain →ₗ[ℚ] ℚ :=
    ε (sheet i) • LinearMap.proj (pf κ (cluster i) (sheet i))
  have read_apply (i : I) (z : Chain) : read i z = ε (sheet i) * z (pf κ (cluster i) (sheet i)) := rfl
  have read_lattice (i : I) (z : Chain) (hz : z ∈ lattice) : read i z ∈ integralScalars := by
    obtain ⟨n, hn⟩ := (mem_integralScalars _).mp (hz (pf κ (cluster i) (sheet i)))
    apply (mem_integralScalars _).mpr
    refine ⟨(-1 : ℤ) ^ cs.length (sheet i) * n, ?_⟩
    rw [read_apply, ← hn]
    push_cast
    rfl
  have read_lower (i : I) (k : List ℕ) (z : Chain) (hz : z ∈ lower k)
      (hi : ¬ grade i < k) : read i z = 0 := by
    rw [read_apply, show z (pf κ (cluster i) (sheet i)) = 0 from hz _ (by
      rintro ⟨A, v, hA, hlt, he⟩
      apply hi
      change lexKey ρ (cluster i) < k
      rwa [pf_labels he]), mul_zero]
  have q_diag (i j : I) (h : ¬ grade i < grade j) :
      read i (q j) = if i = j then 1 else 0 := by
    have hz := later_facet_zero (hc _ (sheet j) (hiF j)).1.1 (sheet i)
      (fun hh => h (lexKey_iff.mp hh))
    rw [read_apply]
    change ε (sheet i) * (a (cluster j) (sheet j) (pf κ (cluster i) (sheet i)) +
      c (cluster j) (sheet j) (pf κ (cluster i) (sheet i))) = _
    rw [hz, add_zero]
    by_cases he : cluster i = cluster j
    · have hcos : (sheet j)⁻¹ * sheet i ∈ P1C53B.WF cs κ (Dset κ m ρ (cluster j)) ↔ i = j := by
        constructor
        · intro hh
          exact Subtype.ext ((raw_rep i).symm.trans
            (((raw_eq _ _ _ _).mpr ⟨he.symm, hh⟩).symm.trans (raw_rep j)))
        · intro hh
          have hr : raw (cluster j) (sheet j) = raw (cluster i) (sheet i) :=
            (raw_rep j).trans ((congrArg Subtype.val hh).symm.trans (raw_rep i).symm)
          exact ((raw_eq _ _ _ _).mp hr).2
      have hab : a (cluster j) (sheet j) (pf κ (cluster i) (sheet i)) =
          if (sheet j)⁻¹ * sheet i ∈ P1C53B.WF cs κ (Dset κ m ρ (cluster j)) then ε (sheet i) else 0 := by
        rw [he]
        exact aB_on_facet hirr hm hρ (hfam.1 _ (hiF j)) _ _
      rw [hab]
      by_cases hsame : i = j
      · rw [ite_eq_left (hcos.mpr hsame), ite_eq_left hsame]
        exact sign_sq _
      · rw [ite_eq_right (mt hcos.mp hsame), ite_eq_right hsame, mul_zero]
    · rw [show a (cluster j) (sheet j) (pf κ (cluster i) (sheet i)) = 0 from
        aB_other_cluster he _ _, ite_eq_right (fun h => he (congrArg cluster h)), mul_zero]
  let action (w : W) : Chain →ₗ[ℚ] Chain := ε w •
    { toFun := actCh cs w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have action_value (w : W) (z : Chain) : action w z = ε w • actCh cs w z := rfl
  have action_lattice (w : W) (z : Chain) (hz : z ∈ lattice) : action w z ∈ lattice := by
    intro S
    have hw : actCh cs w z S ∈ integralScalars := by
      unfold actCh
      exact hz _
    obtain ⟨n, hn⟩ := (mem_integralScalars _).mp hw
    apply (mem_integralScalars _).mpr
    refine ⟨(-1 : ℤ) ^ cs.length w * n, ?_⟩
    rw [action_value, Pi.smul_apply, smul_eq_mul, ← hn]
    push_cast
    rfl
  have q_action (w : W) (i : I) : action w (q i) = q (perm w i) := by
    have happ : perm w i = index (cluster i) (w * sheet i) (hiF i) := send_rep w i
    rw [happ, action_value, q_index _ _ (hiF i)]
    change ε w • actCh cs w (rational (cluster i) (sheet i)) =
      rational (cluster i) (w * sheet i)
    rw [haction _ _ w (hiF i), smul_smul, sign_sq, one_smul]

  have in_span (z : Chain) (hz : IsTopCyc cs κ m ρ family z) :
      z ∈ Submodule.span ℚ (Set.range q) := by
    obtain ⟨s, x, hs, rfl⟩ := hspan z hz
    refine Submodule.sum_mem _ (fun p hp => Submodule.smul_mem _ _ ?_)
    change rational p.1 p.2 ∈ Submodule.span ℚ (Set.range q)
    rw [← q_index p.1 p.2 (hs p hp)]
    exact Submodule.subset_span ⟨index p.1 p.2 (hs p hp), rfl⟩
  have lifts (i : I) : ∃ z, z ∈ lattice ∧ z ∈ Submodule.span ℚ (Set.range q) ∧
      z - q i ∈ lower (grade i) := by
    let C := cluster i
    let u := sheet i
    have hC : family C := hiF i
    obtain ⟨ha, hba⟩ := (hrel C hC).2.1 u
    obtain ⟨z, hz, hrest⟩ := (hexact.2 C hC).2 _ ha hba
    have htop : IsTopCyc cs κ m ρ family z := ⟨by
      intro S hS
      obtain ⟨A, v, hA, _, he⟩ := top_facet hfam (hz.2.1 S hS).1 (hz.2.1 S hS).2
      exact ⟨A, v, hA, he⟩, hz.2.2⟩
    refine ⟨z, (lattice_iff z).mpr hz.1, in_span z htop, ?_⟩
    have hza : z - a C u ∈ lower (grade i) := by
      intro S hS
      have hval := congrFun hrest S
      by_cases hp : InPrev κ ρ family C S
      · have ha0 : a C u S = 0 := by simpa [restrOut, hp] using hval.symm
        have hz0 : z S = 0 := by
          by_contra hzn
          obtain ⟨_, ⟨A, v, hA, hlt, rfl⟩, hsub⟩ := hp
          have he : S = pf κ A v := Finset.eq_of_subset_of_card_le hsub (by
            rw [P1FCP.pf_card, (hfam.1 A hA).2, (hz.2.1 S hzn).2])
          exact hS ⟨A, v, hA, lexKey_iff.mp hlt, he⟩
        simp [Pi.sub_apply, hz0, ha0]
      · have he : z S = a C u S := by simpa [restrOut, hp] using hval
        exact sub_eq_zero.mpr he
    have h := (lower (grade i)).sub_mem hza (corr_lower C u hC)
    change z - (a C u + c C u) ∈ lower (grade i)
    convert h using 1
    abel

  obtain ⟨b, b_int, b_lower, b_action, b_span, b_diag⟩ :=
    integral_filtered_basis grade read lower lattice q perm action (fun _ _ => rfl)
      action_lattice q_action read_lattice read_lower lower_mono q_lower q_diag lifts
  let β (C : Finset Label) (u : W) : Chain := if hC : family C then b (index C u hC) else 0
  have beta_index (C : Finset Label) (u : W) (hC : family C) :
      β C u = b (index C u hC) := dite_eq_left hC
  have bbd (z : Chain) (hz : z ∈ Submodule.span ℚ (Set.range q)) :
      bdCh cs κ m ρ z = 0 := by
    let d := boundary (κ := κ) (m := m) ρ
    have hle : Submodule.span ℚ (Set.range q) ≤ LinearMap.ker d :=
      Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact LinearMap.mem_ker.mpr (hbd _ (sheet i) (hiF i)))
    exact LinearMap.mem_ker.mp (hle hz)
  refine ⟨β, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C u S hC
    rw [beta_index C u hC]
    exact (lattice_iff _).mp (b_int _) S
  · intro C u v hC h
    rw [beta_index C u hC, beta_index C v hC, index_eq C u v hC h]
  · intro C u S hC hS
    by_contra hn
    let i := index C u hC
    have hlow : ¬ earlier (lexKey ρ C) S := by
      rintro ⟨A, v, hA, hlt, he⟩
      exact hn ⟨A, v, hA, lexKey_iff.mpr hlt, he⟩
    have hb0 := b_lower i S hlow
    have hc0 := corr_lower C u hC S hlow
    rw [q_index C u hC] at hb0
    rw [beta_index C u hC] at hS
    apply hS
    change b i S - (a C u S + c C u S) = 0 at hb0
    simpa [hc0] using hb0
  · intro C u hC
    rw [beta_index C u hC]
    apply bbd
    rw [← b_span]
    exact Submodule.subset_span ⟨_, rfl⟩
  · intro C u w hC
    rw [beta_index C u hC, beta_index C (w * u) hC]
    have he := congrArg (fun z : Chain => ε w • z) (b_action w (index C u hC))
    change ε w • (ε w • actCh cs w (b (index C u hC))) = ε w • b (send w (index C u hC)) at he
    simpa only [smul_smul, sign_sq, one_smul, send_index] using he
  · intro s x hs hdist hx p hp
    let get (p : ↥s) := index p.val.1 p.val.2 (hs p.val p.property)
    have hinj : Function.Injective get := by
      intro i j he
      apply Subtype.ext
      by_contra hn
      exact (hdist i.val i.property j.val j.property hn)
        ((raw_eq _ _ _ _).mp (congrArg Subtype.val he))
    let y : I → ℚ := ∑ j : ↥s, Pi.single (get j) (x j.val : ℚ)
    have hyzero : combination b y = 0 := by
      rw [show y = ∑ j : ↥s, Pi.single (get j) (x j.val : ℚ) from rfl, map_sum]
      simp only [combination_single]
      change (∑ j ∈ s.attach, (x j.val : ℚ) • b (get j)) = 0
      have he (j : ↥s) : b (get j) = β j.val.1 j.val.2 :=
        (beta_index _ _ (hs j.val j.property)).symm
      simp_rw [he]
      exact (Finset.sum_attach s (fun p => (x p : ℚ) • β p.1 p.2)).trans hx
    let j : ↥s := ⟨p, hp⟩
    have hyj : y (get j) = (x p : ℚ) := by
      simp only [y, Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · exact Pi.single_eq_same _ _
      · intro l _ hl
        exact Pi.single_eq_of_ne (fun h => hl (hinj h.symm)) _
      · simp
    have hz := lower_coefficients grade read b b_diag y (grade (get j))
      (fun i _ => by simp [hyzero]) (get j) (lt_irrefl _)
    rw [hyj] at hz
    exact_mod_cast hz
  · intro z hz hzI
    have hmem : z ∈ LinearMap.range (combination b) := by
      rw [combination_range, b_span]
      exact in_span z hz
    obtain ⟨y, hy⟩ := hmem
    have hInt := integral_coefficients grade read b b_diag lattice read_lattice y
      (fun i _ => b_int i) (hy.symm ▸ (lattice_iff z).mpr hzI)
    choose x hx using fun i => (mem_integralScalars _).mp (hInt i)
    let out (i : I) := (cluster i, sheet i)
    have hout : Function.Injective out := by
      intro i j he
      apply Subtype.ext
      exact (raw_rep i).symm.trans ((congrArg (fun p : Finset Label × W => raw p.1 p.2) he).trans (raw_rep j))
    let t (p : Finset Label × W) : ℤ := if h : family p.1 then x (index p.1 p.2 h) else 0
    refine ⟨Finset.univ.image out, t, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hiF i
    · rw [← hy, combination_apply, Finset.sum_image (fun i _ j _ h => hout h)]
      apply Finset.sum_congr rfl
      intro i _
      have h₁ : t (out i) = x i := by simp only [t, out, dite_eq_left (hiF i), index_rep i]
      have h₂ : β (out i).1 (out i).2 = b i := by
        rw [beta_index _ _ (hiF i), index_rep i]
      rw [h₁, h₂, hx]

end Parking

end

end HXP1INTBAux

open private full_admissible positive_admissible from Library.Steps.P1hom

set_option maxHeartbeats 3500000 in
theorem P1INTB.unitProof_P1INTB : P1INTB.UNIT_P1INTB := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  have hR : P1REL.PROP71R := P1REL.unitProof_P1REL
  obtain ⟨⟨_, r, e⟩, ⟨_, r', e'⟩⟩ := hR B W M cs hirr χ m hm ρ hρ ρ' hρ'
  obtain ⟨h, h'⟩ := P1HOM.unitProof_P1HOM.1 B W M cs hirr χ m hm ρ hρ ρ' hρ'
  exact ⟨HXP1INTBAux.integral_basis_of_relative hirr hm hρ
      (full_admissible hirr hm hρ) h r e,
    HXP1INTBAux.integral_basis_of_relative hirr hm hρ'
      (positive_admissible hirr hm hρ') h' r' e'⟩
