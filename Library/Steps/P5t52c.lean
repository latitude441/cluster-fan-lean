/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P5t42
public import Library.Steps.P5p41
public import Library.Steps.P5t33r
public import Library.Base062.Exch

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5T52C

open F16 Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The projection `π` to the coordinates of colour `b` (`J`), the others set to `0`. -/
noncomputable def piJ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (x : B →₀ ℝ) : B → ℝ :=
  fun i => if χ.colour i = b then x i else 0

/-- `σ` of the `SR`-orbit of `b`: `b` if `SR b = b`, else `b + SR b`. -/
noncomputable def sigR [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : B →₀ ℝ) : B →₀ ℝ :=
  if P5T33R.SRphi χ b = b then b else b + P5T33R.SRphi χ b

/-- Theorem 5.2 (c), first two sentences, for `F = S` (`J` = colour `false`). -/
def T52CS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs),
      (⋃ T ∈ (gammaC χ).filter (fun T => T.image (Sphi χ) = T), piJ χ false '' P5T42.coneT (T.image (P5T42.sig χ))) =
        {z | ∀ i, χ.colour i = true → z i = 0} ∧
      (∀ T ∈ gammaC χ, T.image (Sphi χ) = T →
        LinearIndependent ℝ (fun y : T.image (P5T42.sig χ) => piJ χ false (y : B →₀ ℝ))) ∧
      (∀ T ∈ gammaC χ, ∀ T' ∈ gammaC χ, T.image (Sphi χ) = T → T'.image (Sphi χ) = T' →
        piJ χ false '' P5T42.coneT (T.image (P5T42.sig χ)) ∩ piJ χ false '' P5T42.coneT (T'.image (P5T42.sig χ)) =
          piJ χ false '' P5T42.coneT ((T ∩ T').image (P5T42.sig χ))) ∧
      (∀ T ∈ gammaC χ, ∀ T' ∈ gammaC χ, T.image (Sphi χ) = T → T'.image (Sphi χ) = T' →
        (piJ χ false '' P5T42.coneT (T.image (P5T42.sig χ)) ⊆ piJ χ false '' P5T42.coneT (T'.image (P5T42.sig χ)) ↔
          T ⊆ T')) ∧
      (∀ T ∈ gammaC χ, T.image (Sphi χ) = T → ∀ U ⊆ T.image (P5T42.sig χ),
        ∃ T' ∈ gammaC χ, T'.image (Sphi χ) = T' ∧ T' ⊆ T ∧
          piJ χ false '' P5T42.coneT U = piJ χ false '' P5T42.coneT (T'.image (P5T42.sig χ)))

/-- Theorem 5.2 (c), first two sentences, for `F = SR` (`J` = colour `true`). -/
def T52CR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs),
      (⋃ T ∈ (gammaC χ).filter (fun T => T.image (P5T33R.SRphi χ) = T), piJ χ true '' P5T42.coneT (T.image (sigR χ))) =
        {z | ∀ i, χ.colour i = false → z i = 0} ∧
      (∀ T ∈ gammaC χ, T.image (P5T33R.SRphi χ) = T →
        LinearIndependent ℝ (fun y : T.image (sigR χ) => piJ χ true (y : B →₀ ℝ))) ∧
      (∀ T ∈ gammaC χ, ∀ T' ∈ gammaC χ, T.image (P5T33R.SRphi χ) = T → T'.image (P5T33R.SRphi χ) = T' →
        piJ χ true '' P5T42.coneT (T.image (sigR χ)) ∩ piJ χ true '' P5T42.coneT (T'.image (sigR χ)) =
          piJ χ true '' P5T42.coneT ((T ∩ T').image (sigR χ))) ∧
      (∀ T ∈ gammaC χ, ∀ T' ∈ gammaC χ, T.image (P5T33R.SRphi χ) = T → T'.image (P5T33R.SRphi χ) = T' →
        (piJ χ true '' P5T42.coneT (T.image (sigR χ)) ⊆ piJ χ true '' P5T42.coneT (T'.image (sigR χ)) ↔ T ⊆ T')) ∧
      (∀ T ∈ gammaC χ, T.image (P5T33R.SRphi χ) = T → ∀ U ⊆ T.image (sigR χ),
        ∃ T' ∈ gammaC χ, T'.image (P5T33R.SRphi χ) = T' ∧ T' ⊆ T ∧
          piJ χ true '' P5T42.coneT U = piJ χ true '' P5T42.coneT (T'.image (sigR χ)))

/-- Theorem 5.2 (c), first two sentences, both maps. -/
def UNIT_P5T52C : Prop := T52CS ∧ T52CR

end P5T52C

namespace HXP5T52CAux

open F16 Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem coneT_mono {U U' : Finset (B →₀ ℝ)} (h : U ⊆ U') : P5T42.coneT U ⊆ P5T42.coneT U' := by
  rintro x ⟨c, hc, rfl⟩
  refine ⟨fun b => if b ∈ U then c b else 0, fun b _ => ?_, ?_⟩
  · by_cases hb : b ∈ U
    · simp only [if_pos hb]; exact hc b hb
    · simp only [if_neg hb, le_refl]
  · have e : ∑ b ∈ U', (if b ∈ U then c b else 0) • b = ∑ b ∈ U, (if b ∈ U then c b else 0) • b :=
      (Finset.sum_subset h (fun b _ hb => by rw [if_neg hb, zero_smul])).symm
    rw [e]
    exact Finset.sum_congr rfl (fun b hb => by rw [if_pos hb])

theorem span_coneT (U : Finset (B →₀ ℝ)) :
    Submodule.span ℝ (P5T42.coneT U) = Submodule.span ℝ (↑U : Set (B →₀ ℝ)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨c, -, rfl⟩
    exact Submodule.sum_mem _ (fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span hb))
  · apply Submodule.span_mono
    intro b hb
    refine ⟨fun u => if u = b then 1 else 0, fun u _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', if_pos (Finset.mem_coe.1 hb)]

theorem piJ_add [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (x y : B →₀ ℝ) :
    P5T52C.piJ χ b (x + y) = P5T52C.piJ χ b x + P5T52C.piJ χ b y := by
  funext i
  simp only [P5T52C.piJ, Pi.add_apply, Finsupp.add_apply]
  split_ifs <;> simp

theorem piJ_smul [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (r : ℝ) (x : B →₀ ℝ) :
    P5T52C.piJ χ b (r • x) = r • P5T52C.piJ χ b x := by
  funext i
  simp only [P5T52C.piJ, Pi.smul_apply, Finsupp.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem piJ_sum [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) {ι : Type} (s : Finset ι)
    (f : ι → B →₀ ℝ) : P5T52C.piJ χ b (∑ i ∈ s, f i) = ∑ i ∈ s, P5T52C.piJ χ b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext i
    unfold P5T52C.piJ
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, piJ_add, ih]

section Core

variable [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hir : IsIrreducible M)
  (χ : Bicolouring cs)

theorem tau_eq : P5P41.tau χ = P5T42.tau χ := by
  funext x
  unfold P5P41.tau P5T42.tau P5P41.aij P5T42.aij
  rfl

include hir in
theorem fix_of_mem (T : Finset (B →₀ ℝ)) (hT : T ∈ gammaC χ) (hS : T.image (Sphi χ) = T) {x : B →₀ ℝ}
    (hx : x ∈ P5T42.coneT (T.image (P5T42.sig χ))) : P5T42.tau χ x = x := by
  have h := (P5T42.unitProof_P5T42.1 B W M cs hir χ T hT hS).1
  rw [← h] at hx
  exact hx.2

include hir in
theorem fix_unique {x x' : B →₀ ℝ} (hx : P5T42.tau χ x = x) (hx' : P5T42.tau χ x' = x')
    (h : P5T52C.piJ χ false x = P5T52C.piJ χ false x') : x = x' := by
  obtain ⟨-, h2⟩ := P5P41.unitProof_P5P41.2.2 B W M cs hir χ
  rw [tau_eq] at h2
  obtain ⟨x0, -, hu⟩ := h2 (fun j => x j)
  have e1 := hu x ⟨hx, fun j _ => rfl⟩
  have e2 := hu x' ⟨hx', fun j hj => by
    have := congrFun h j
    simp only [P5T52C.piJ, if_pos hj] at this
    exact this.symm⟩
  exact e1.trans e2.symm

include hir in
theorem fix_exists (z : B → ℝ) (hz : ∀ i, χ.colour i = true → z i = 0) :
    ∃ x : B →₀ ℝ, P5T42.tau χ x = x ∧ P5T52C.piJ χ false x = z := by
  obtain ⟨-, h2⟩ := P5P41.unitProof_P5P41.2.2 B W M cs hir χ
  rw [tau_eq] at h2
  obtain ⟨x, ⟨hx, hxz⟩, -⟩ := h2 z
  refine ⟨x, hx, funext fun i => ?_⟩
  unfold P5T52C.piJ
  by_cases hi : χ.colour i = false
  · rw [if_pos hi]
    exact hxz i hi
  · rw [if_neg hi]
    exact (hz i (by simpa using hi)).symm

theorem stable_inter (T T' : Finset (B →₀ ℝ)) (hT : T ∈ gammaC χ) (hS : T.image (Sphi χ) = T)
    (hS' : T'.image (Sphi χ) = T') : (T ∩ T').image (Sphi χ) = T ∩ T' := by
  have hsub : T ⊆ aPos cs := by
    simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hT
    exact hT.1
  apply Finset.Subset.antisymm
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    have hb' := Finset.mem_inter.1 hb
    refine Finset.mem_inter.2 ⟨?_, ?_⟩
    · rw [← hS]; exact Finset.mem_image_of_mem _ hb'.1
    · rw [← hS']; exact Finset.mem_image_of_mem _ hb'.2
  · intro a ha
    have ha' := Finset.mem_inter.1 ha
    refine Finset.mem_image.2 ⟨Sphi χ a, Finset.mem_inter.2 ⟨?_, ?_⟩, F44.Bridge.sphi_sphi cs χ (hsub ha'.1)⟩
    · rw [← hS]; exact Finset.mem_image_of_mem _ ha'.1
    · rw [← hS']; exact Finset.mem_image_of_mem _ ha'.2

end Core

theorem coreS : P5T52C.T52CS := by
  intro B W _ _ M _ _ cs hir χ
  obtain ⟨b1, b2, b3⟩ := P5T42.unitProof_P5T42.2 B W M cs hir χ
  have hcx := (F16.gammaC_isComplex cs χ).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (c1)
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_filter, exists_prop, Set.mem_setOf_eq]
    constructor
    · rintro ⟨T, -, x, -, rfl⟩ i hi
      unfold P5T52C.piJ
      rw [if_neg (by simp [hi])]
    · intro hz
      obtain ⟨x, hx, rfl⟩ := fix_exists cs hir χ z hz
      have hxU : x ∈ {x | P5T42.tau χ x = x} := hx
      rw [b1] at hxU
      simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop] at hxU
      obtain ⟨T, hT, hxT⟩ := hxU
      exact ⟨T, hT, x, hxT, rfl⟩
  · -- (c2)
    intro T hT hS
    have hind := (P5T42.unitProof_P5T42.1 B W M cs hir χ T hT hS).2.1
    rw [linearIndependent_iff'] at hind ⊢
    intro s g hg i hi
    let U := T.image (P5T42.sig χ)
    let cp : (B →₀ ℝ) → ℝ := fun b => if h : b ∈ U then (if (⟨b, h⟩ : U) ∈ s then max (g ⟨b, h⟩) 0 else 0) else 0
    let cn : (B →₀ ℝ) → ℝ := fun b => if h : b ∈ U then (if (⟨b, h⟩ : U) ∈ s then max (-g ⟨b, h⟩) 0 else 0) else 0
    have hsum : ∀ c : (B →₀ ℝ) → ℝ, ∑ b ∈ U, c b • b = ∑ y : U, c y • (y : B →₀ ℝ) := by
      intro c
      rw [← Finset.sum_coe_sort U]
    have hp : ∑ b ∈ U, cp b • b = ∑ y ∈ s, max (g y) 0 • (y : B →₀ ℝ) := by
      rw [hsum, ← Finset.sum_subset (Finset.subset_univ s)]
      · apply Finset.sum_congr rfl
        intro y hy
        simp [cp, hy]
      · intro y _ hy
        simp [cp, hy]
    have hn : ∑ b ∈ U, cn b • b = ∑ y ∈ s, max (-g y) 0 • (y : B →₀ ℝ) := by
      rw [hsum, ← Finset.sum_subset (Finset.subset_univ s)]
      · apply Finset.sum_congr rfl
        intro y hy
        simp [cn, hy]
      · intro y _ hy
        simp [cn, hy]
    have hpc : ∑ b ∈ U, cp b • b ∈ P5T42.coneT U := ⟨cp, fun b _ => by
      simp only [cp]; split_ifs <;> simp [le_max_right], rfl⟩
    have hnc : ∑ b ∈ U, cn b • b ∈ P5T42.coneT U := ⟨cn, fun b _ => by
      simp only [cn]; split_ifs <;> simp [le_max_right], rfl⟩
    have hpi : P5T52C.piJ χ false (∑ b ∈ U, cp b • b) = P5T52C.piJ χ false (∑ b ∈ U, cn b • b) := by
      rw [hp, hn, piJ_sum, piJ_sum]
      simp only [piJ_smul]
      have hg' : ∑ y ∈ s, g y • P5T52C.piJ χ false (y : B →₀ ℝ) = 0 := hg
      have : ∑ y ∈ s, max (g y) 0 • P5T52C.piJ χ false (y : B →₀ ℝ) -
          ∑ y ∈ s, max (-g y) 0 • P5T52C.piJ χ false (y : B →₀ ℝ) = 0 := by
        rw [← Finset.sum_sub_distrib, ← hg']
        apply Finset.sum_congr rfl
        intro y _
        rw [← sub_smul]
        congr 1
        rcases le_total 0 (g y) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      exact sub_eq_zero.1 this
    have heq := fix_unique cs hir χ (fix_of_mem cs hir χ T hT hS hpc) (fix_of_mem cs hir χ T hT hS hnc) hpi
    rw [hp, hn] at heq
    have hz : ∑ y ∈ s, g y • (y : B →₀ ℝ) = 0 := by
      have : ∑ y ∈ s, max (g y) 0 • (y : B →₀ ℝ) - ∑ y ∈ s, max (-g y) 0 • (y : B →₀ ℝ) = 0 :=
        sub_eq_zero.2 heq
      rw [← Finset.sum_sub_distrib] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro y _
      rw [← sub_smul]
      congr 1
      rcases le_total 0 (g y) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    exact hind s g hz i hi
  · -- (c3)
    intro T hT T' hT' hS hS'
    apply Set.Subset.antisymm
    · rintro z ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx⟩⟩
      have e := fix_unique cs hir χ (fix_of_mem cs hir χ T' hT' hS' hx') (fix_of_mem cs hir χ T hT hS hx) hxx
      rw [e] at hx'
      rw [← b3 T hT T' hT' hS hS']
      exact ⟨x, ⟨hx, hx'⟩, rfl⟩
    · rw [← b3 T hT T' hT' hS hS']
      exact Set.image_inter_subset _ _ _
  · -- (c4)
    intro T hT T' hT' hS hS'
    constructor
    · intro hsub
      have hCC : P5T42.coneT (T.image (P5T42.sig χ)) ⊆ P5T42.coneT (T'.image (P5T42.sig χ)) := by
        intro x hx
        obtain ⟨x', hx', hπ⟩ := hsub (Set.mem_image_of_mem _ hx)
        have e := fix_unique cs hir χ (fix_of_mem cs hir χ T' hT' hS' hx') (fix_of_mem cs hir χ T hT hS hx) hπ
        rw [← e]
        exact hx'
      have hEq : P5T42.coneT (T.image (P5T42.sig χ)) = P5T42.coneT ((T ∩ T').image (P5T42.sig χ)) := by
        rw [← b3 T hT T' hT' hS hS']
        exact (Set.inter_eq_left.2 hCC).symm
      have hTi : T ∩ T' ∈ gammaC χ := hcx T hT _ Finset.inter_subset_left
      have hSi := stable_inter cs χ T T' hT hS hS'
      have r1 := (P5T42.unitProof_P5T42.1 B W M cs hir χ T hT hS).2.2
      have r2 := (P5T42.unitProof_P5T42.1 B W M cs hir χ (T ∩ T') hTi hSi).2.2
      rw [← span_coneT, hEq, span_coneT, r2] at r1
      have hsubO : ((T ∩ T').image fun b => ({b, Sphi χ b} : Finset (B →₀ ℝ))) ⊆
          (T.image fun b => ({b, Sphi χ b} : Finset (B →₀ ℝ))) :=
        Finset.image_subset_image Finset.inter_subset_left
      have hO := Finset.eq_of_subset_of_card_le hsubO (le_of_eq r1.symm)
      intro b hb
      have hbO : ({b, Sphi χ b} : Finset (B →₀ ℝ)) ∈ ((T ∩ T').image fun b => ({b, Sphi χ b} : Finset (B →₀ ℝ))) := by
        rw [hO]; exact Finset.mem_image_of_mem _ hb
      obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 hbO
      have hc' := Finset.mem_inter.1 hc
      have hbin : b ∈ ({c, Sphi χ c} : Finset (B →₀ ℝ)) := by rw [hcb]; simp
      rcases Finset.mem_insert.1 hbin with h | h
      · rw [h]; exact hc'.2
      · rw [Finset.mem_singleton.1 h, ← hS']; exact Finset.mem_image_of_mem _ hc'.2
    · intro hTT
      exact Set.image_mono (coneT_mono (Finset.image_subset_image hTT))
  · -- (c5)
    intro T hT hS U hU
    obtain ⟨T', hT', hS'', hTT, hcone⟩ := b2 T hT hS U hU
    exact ⟨T', hT', hS'', hTT, by rw [hcone]⟩

theorem partS : P5T52C.T52CS := coreS

theorem partR : P5T52C.T52CR := by
  intro B W _ _ M _ _ cs hir χ
  obtain ⟨c1, c2, c3, c4, c5⟩ := partS B W M cs hir (F62.swapChi χ)
  have hγ := F62.Shared.gammaC_swapChi cs χ
  have hsubA : ∀ T ∈ gammaC χ, T ⊆ aPos cs := by
    intro T hT
    simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hT
    exact hT.1
  have hS : ∀ T ∈ gammaC χ, T.image (Sphi (F62.swapChi χ)) = T.image (P5T33R.SRphi χ) := fun T hT =>
    Finset.image_congr (fun a ha => (F62.Exch.sphi_rphi cs χ a (hsubA T hT ha)).symm)
  have hsig : ∀ T : Finset (B →₀ ℝ), T ⊆ aPos cs → T.image (P5T42.sig (F62.swapChi χ)) = T.image (P5T52C.sigR χ) := by
    intro T hT
    apply Finset.image_congr
    intro b hb
    have e := F62.Exch.sphi_rphi cs χ b (hT hb)
    unfold P5T42.sig P5T52C.sigR
    by_cases h : Sphi (F62.swapChi χ) b = b
    · rw [if_pos h, if_pos (show P5T33R.SRphi χ b = b from e.trans h)]
    · rw [if_neg h, if_neg (show ¬ P5T33R.SRphi χ b = b from fun h' => h (e.symm.trans h'))]
      exact congrArg (b + ·) e.symm
  have hpi : P5T52C.piJ (F62.swapChi χ) false = P5T52C.piJ χ true := by
    funext x i
    unfold P5T52C.piJ
    simp [F62.swapChi]
  rw [hγ, hpi] at c1 c2 c3 c4 c5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext z
    have hz := Set.ext_iff.1 c1 z
    simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop, Set.mem_setOf_eq] at hz ⊢
    constructor
    · rintro ⟨T, ⟨hT, hTS⟩, hzT⟩
      have h := hz.1 ⟨T, ⟨hT, (hS T hT).trans hTS⟩, by rwa [hsig T (hsubA T hT)]⟩
      intro i hi
      exact h i (by simp [F62.swapChi, hi])
    · intro hz'
      obtain ⟨T, ⟨hT, hTS⟩, hzT⟩ := hz.2 (fun i hi => hz' i (by simpa [F62.swapChi] using hi))
      exact ⟨T, ⟨hT, (hS T hT).symm.trans hTS⟩, by rwa [hsig T (hsubA T hT)] at hzT⟩
  · intro T hT hTS
    have h := c2 T hT ((hS T hT).trans hTS)
    rwa [hsig T (hsubA T hT)] at h
  · intro T hT T' hT' hTS hTS'
    have h := c3 T hT T' hT' ((hS T hT).trans hTS) ((hS T' hT').trans hTS')
    rwa [hsig T (hsubA T hT), hsig T' (hsubA T' hT'),
      hsig (T ∩ T') (fun a ha => hsubA T hT (Finset.mem_inter.1 ha).1)] at h
  · intro T hT T' hT' hTS hTS'
    have h := c4 T hT T' hT' ((hS T hT).trans hTS) ((hS T' hT').trans hTS')
    rwa [hsig T (hsubA T hT), hsig T' (hsubA T' hT')] at h
  · intro T hT hTS U hU
    rw [← hsig T (hsubA T hT)] at hU
    obtain ⟨T', hT', hS'', hTT, hcone⟩ := c5 T hT ((hS T hT).trans hTS) U hU
    refine ⟨T', hT', (hS T' hT').symm.trans hS'', hTT, ?_⟩
    rw [hcone, hsig T' (hsubA T' hT')]

theorem unit : P5T52C.UNIT_P5T52C := ⟨partS, partR⟩

end HXP5T52CAux

theorem P5T52C.unitProof_P5T52C : P5T52C.UNIT_P5T52C := HXP5T52CAux.unit
