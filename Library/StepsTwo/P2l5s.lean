/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2l1f

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2L5S

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

/-- `χ_C(X_C, t)` at a real `t`: -/
noncomputable def chiCR (cs : CoxeterSystem M W) (C : Set W) (ν : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (P : Submodule ℝ (B →₀ ℝ)) (t : ℝ) : ℝ :=
  ∑ᶠ (F : Submodule ℝ (B →₀ ℝ)) (_ : P2L1F.IsCFlat cs C F ∧ F ≤ P),
    (ν P F : ℝ) * t ^ (Module.finrank ℝ F - (Fintype.card B - P2L1F.rankC cs C))

open Classical in
/-- `T(Y, X; m) = ∏_C χ_C(X_C, 1 + m h_C)` at a real `m` (`0` unless `Y ⊆ X`): -/
noncomputable def TmR (cs : CoxeterSystem M W) (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (Y X : Submodule ℝ (B →₀ ℝ)) (m : ℝ) : ℝ :=
  if Y ≤ X then ∏ᶠ (C : Set W) (_ : P2L1F.IsComp cs Y C),
    chiCR cs C (ν C) (P2L1F.PC cs C X) (1 + m * (P2L1F.coxNumC cs C : ℝ)) else 0

open Classical in
/-- `B_m(Y, X) = ∏_C (m h_C)^(dim X_C)` at a real `m` (`0` unless `Y ⊆ X`): -/
noncomputable def BmR (cs : CoxeterSystem M W) (Y X : Submodule ℝ (B →₀ ℝ)) (m : ℝ) : ℝ :=
  if Y ≤ X then ∏ᶠ (C : Set W) (_ : P2L1F.IsComp cs Y C), (m * (P2L1F.coxNumC cs C : ℝ)) ^ P2L1F.dimXC cs C X else 0

end Defs

/-- **Lemma 5 of the earlier paper on refined enumeration at every real `m, a, b`.** For every finite irreducible Coxeter group, `μ` the Möbius function of its
lattice of flats and `ν C` that of the lattice of flats of each component `C` of each `W_Y`: (1) `T(m) = E B_m M` at every pair of
flats `Y ⊆ X`, (2) `(E B_m)(0, X) = (1 + m h)^(dim X)`, (3) `T(a + b) = T(b) T(a)`; every `m, a, b ∈ ℝ`. -/
def LEM5S : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
      (∀ (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W), P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C)) →
    (∀ (Y X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs Y → P2T1.IsFlat cs X → Y ≤ X → ∀ m : ℝ,
        TmR cs ν Y X m =
          ∑ᶠ (Z₁ : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Z₁ ∧ Y ≤ Z₁ ∧ Z₁ ≤ X),
            ∑ᶠ (Z₂ : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Z₂ ∧ Z₁ ≤ Z₂ ∧ Z₂ ≤ X), BmR cs Z₁ Z₂ m * (μ X Z₂ : ℝ)) ∧
    (∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X → ∀ m : ℝ,
        ∑ᶠ (Z : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Z ∧ Z ≤ X), BmR cs Z X m =
          (1 + m * (P2L2.hC χ : ℝ)) ^ Module.finrank ℝ X) ∧
    (∀ (Y X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs Y → P2T1.IsFlat cs X → Y ≤ X → ∀ a b : ℝ,
        TmR cs ν Y X (a + b) =
          ∑ᶠ (Z : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Z ∧ Y ≤ Z ∧ Z ≤ X), TmR cs ν Y Z b * TmR cs ν Z X a)

/-- Lemma 5 at every real parameter, no hypothesis. -/
def UNIT_P2L5S : Prop := LEM5S

end P2L5S

namespace HXP2L5SAux

open Polynomial

/-- `f` is a polynomial function on `ℝ`. -/
def IsPF (f : ℝ → ℝ) : Prop := ∃ p : Polynomial ℝ, ∀ x, f x = p.eval x

theorem IsPF.const (c : ℝ) : IsPF (fun _ => c) := ⟨C c, fun x => by simp⟩

theorem IsPF.id : IsPF (fun x => x) := ⟨X, fun x => by simp⟩

theorem IsPF.add {f g : ℝ → ℝ} (hf : IsPF f) (hg : IsPF g) : IsPF (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x => by simp [hp, hq]⟩

theorem IsPF.sub {f g : ℝ → ℝ} (hf : IsPF f) (hg : IsPF g) : IsPF (fun x => f x - g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun x => by simp [hp, hq]⟩

theorem IsPF.mul {f g : ℝ → ℝ} (hf : IsPF f) (hg : IsPF g) : IsPF (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x => by simp [hp, hq]⟩

theorem IsPF.pow {f : ℝ → ℝ} (hf : IsPF f) (n : ℕ) : IsPF (fun x => f x ^ n) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ n, fun x => by simp [hp]⟩

theorem IsPF.ite (P : Prop) {inst : Decidable P} {f g : ℝ → ℝ} (hf : IsPF f) (hg : IsPF g) :
    IsPF (fun x => if P then f x else g x) := by
  by_cases h : P
  · simpa [h] using hf
  · simpa [h] using hg

theorem IsPF.finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IsPF (g i)) :
    IsPF (fun x => ∑ i ∈ s, g i x) := by
  have h := Finset.sum_induction g IsPF (fun a b ha hb => IsPF.add ha hb) (IsPF.const 0) hg
  convert h using 1
  funext x
  rw [Finset.sum_apply]

theorem IsPF.finset_prod {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IsPF (g i)) :
    IsPF (fun x => ∏ i ∈ s, g i x) := by
  have h := Finset.prod_induction g IsPF (fun a b ha hb => IsPF.mul ha hb) (IsPF.const 1) hg
  convert h using 1
  funext x
  rw [Finset.prod_apply]

/-- A polynomial function on `ℝ` that vanishes at every integer vanishes everywhere. -/
theorem IsPF.eq_zero_of_int {f : ℝ → ℝ} (hf : IsPF f) (h : ∀ n : ℤ, f n = 0) : ∀ x, f x = 0 := by
  obtain ⟨p, hp⟩ := hf
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := Set.range (fun n : ℤ => (n : ℝ)))
    · rintro _ ⟨n, rfl⟩
      show p.eval (n : ℝ) = 0
      rw [← hp]
      exact h n
    · exact Set.infinite_range_of_injective Int.cast_injective
  intro x
  rw [hp, hp0, eval_zero]

/-- Two variables: polynomial in each, zero at every pair of integers, so zero everywhere. -/
theorem two_var {F : ℝ → ℝ → ℝ} (hA : ∀ b, IsPF (fun a => F a b)) (hB : ∀ a, IsPF (fun b => F a b))
    (h : ∀ a b : ℤ, F a b = 0) : ∀ a b : ℝ, F a b = 0 := by
  have h1 : ∀ (b : ℤ) (a : ℝ), F a b = 0 := fun b => IsPF.eq_zero_of_int (hA b) (fun n => h n b)
  intro a b
  exact IsPF.eq_zero_of_int (hB a) (fun n => h1 n a) b

/-- A `finsum` over a finite set of indices is the `Finset` sum over that set. -/
theorem finsum_cond_eq {ι M' : Type*} [AddCommMonoid M'] (P : ι → Prop) (hP : {i | P i}.Finite) (f : ι → M') :
    ∑ᶠ (i) (_ : P i), f i = ∑ i ∈ hP.toFinset, f i :=
  finsum_mem_eq_finite_toFinset_sum f hP

/-- A `finprod` over a finite index type is the `Finset` product over the set of indices. -/
theorem finprod_cond_eq_fin {α M' : Type*} [Finite α] [CommMonoid M'] (P : α → Prop) (f : α → M') :
    ∏ᶠ (i) (_ : P i), f i = ∏ i ∈ (Set.toFinite {i | P i}).toFinset, f i :=
  finprod_mem_eq_finite_toFinset_prod f (Set.toFinite _)

/-- A `finsum` over the flats with a further condition is a `Finset` sum. -/
theorem finsum_flat {B W : Type} [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {M' : Type*} [AddCommMonoid M'] (Q : Submodule ℝ (B →₀ ℝ) → Prop) (f : Submodule ℝ (B →₀ ℝ) → M') :
    ∑ᶠ (Z : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Z ∧ Q Z), f Z =
      ∑ Z ∈ ((HXP2L1FAux.finite_flats cs).subset (t := {Z | P2T1.IsFlat cs Z ∧ Q Z}) (fun Z h => h.1)).toFinset, f Z :=
  finsum_cond_eq (fun Z => P2T1.IsFlat cs Z ∧ Q Z) _ f

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

omit [Fintype B] [DecidableEq B] [DecidableEq W] in
theorem cflats_finite (cs : CoxeterSystem M W) (Cc : Set W) (P : Submodule ℝ (B →₀ ℝ)) :
    {F | P2L1F.IsCFlat cs Cc F ∧ F ≤ P}.Finite := by
  refine (Set.finite_range (fun A : Finset W => ⨅ t ∈ A, PRINTBR.fixSp cs t)).subset ?_
  rintro F ⟨⟨A, _, hF⟩, _⟩
  exact ⟨A, hF.symm⟩

omit [DecidableEq B] [DecidableEq W] in
theorem chiCR_pf (cs : CoxeterSystem M W) (Cc : Set W) (ν : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (P : Submodule ℝ (B →₀ ℝ)) {f : ℝ → ℝ} (hf : IsPF f) : IsPF (fun x => P2L5S.chiCR cs Cc ν P (f x)) := by
  have hs := cflats_finite cs Cc P
  unfold P2L5S.chiCR
  simp only [finsum_cond_eq _ hs]
  exact IsPF.finset_sum _ _ (fun F _ => (IsPF.const _).mul (hf.pow _))

omit [DecidableEq B] [DecidableEq W] in
theorem chiCR_cast (cs : CoxeterSystem M W) (Cc : Set W) (ν : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (P : Submodule ℝ (B →₀ ℝ)) (q : ℚ) : P2L5S.chiCR cs Cc ν P (q : ℝ) = ((P2L1F.chiC cs Cc ν P q : ℚ) : ℝ) := by
  have hs := cflats_finite cs Cc P
  unfold P2L5S.chiCR P2L1F.chiC
  rw [finsum_cond_eq _ hs, finsum_cond_eq _ hs, Rat.cast_sum]
  refine Finset.sum_congr rfl (fun F _ => ?_)
  push_cast <;> rfl

omit [DecidableEq B] [DecidableEq W] in
theorem TmR_pf (cs : CoxeterSystem M W) (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (Y X : Submodule ℝ (B →₀ ℝ)) {φ : ℝ → ℝ} (hφ : IsPF φ) : IsPF (fun m => P2L5S.TmR cs ν Y X (φ m)) := by
  unfold P2L5S.TmR
  apply IsPF.ite
  · simp only [finprod_cond_eq_fin]
    exact IsPF.finset_prod _ _ (fun Cc _ => chiCR_pf cs Cc (ν Cc) _ ((IsPF.const 1).add (hφ.mul (IsPF.const _))))
  · exact IsPF.const 0

omit [DecidableEq B] [DecidableEq W] in
theorem BmR_pf (cs : CoxeterSystem M W) (Y X : Submodule ℝ (B →₀ ℝ)) :
    IsPF (fun m => P2L5S.BmR cs Y X m) := by
  unfold P2L5S.BmR
  apply IsPF.ite
  · simp only [finprod_cond_eq_fin]
    exact IsPF.finset_prod _ _ (fun Cc _ => (IsPF.id.mul (IsPF.const _)).pow _)
  · exact IsPF.const 0

omit [DecidableEq B] [DecidableEq W] in
theorem TmR_cast (cs : CoxeterSystem M W) (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (Y X : Submodule ℝ (B →₀ ℝ)) (n : ℤ) : P2L5S.TmR cs ν Y X (n : ℝ) = ((P2L1F.Tm cs ν Y X n : ℚ) : ℝ) := by
  classical
  unfold P2L5S.TmR P2L1F.Tm
  split_ifs
  · simp only [finprod_cond_eq_fin, Rat.cast_prod]
    refine Finset.prod_congr rfl (fun Cc _ => ?_)
    rw [show (1 + (n : ℝ) * ((P2L1F.coxNumC cs Cc : ℚ) : ℝ)) = ((1 + (n : ℚ) * P2L1F.coxNumC cs Cc : ℚ) : ℝ) by
      push_cast <;> ring]
    exact chiCR_cast cs Cc (ν Cc) _ _
  · simp

omit [DecidableEq B] [DecidableEq W] in
theorem BmR_cast (cs : CoxeterSystem M W) (Y X : Submodule ℝ (B →₀ ℝ)) (n : ℤ) :
    P2L5S.BmR cs Y X (n : ℝ) = ((P2L1F.Bm cs Y X n : ℚ) : ℝ) := by
  classical
  unfold P2L5S.BmR P2L1F.Bm
  split_ifs
  · simp only [finprod_cond_eq_fin, Rat.cast_prod]
    refine Finset.prod_congr rfl (fun Cc _ => ?_)
    push_cast <;> ring
  · simp

end HXP2L5SAux

open HXP2L5SAux in
theorem P2L5S.unitProof_P2L5S : P2L5S.UNIT_P2L5S := by
  intro B W _ _ _ _ _ M cs χ hirr μ hμ ν hν
  obtain ⟨c1, c2, c3⟩ := P2L1F.unitProof_P2L1F B W M cs χ hirr μ hμ ν hν
  refine ⟨?_, ?_, ?_⟩
  · intro Y X hY hX hYX m
    rw [← sub_eq_zero]
    revert m
    apply IsPF.eq_zero_of_int
    · simp only [finsum_flat]
      exact (TmR_pf cs ν Y X IsPF.id).sub (IsPF.finset_sum _ _ (fun Z₁ _ =>
        IsPF.finset_sum _ _ (fun Z₂ _ => (BmR_pf cs Z₁ Z₂).mul (IsPF.const _))))
    · intro n
      have h1 := c1 Y X hY hX hYX n
      simp only [finsum_flat] at h1 ⊢
      simp only [TmR_cast, BmR_cast, h1]
      push_cast <;> ring
  · intro X hX m
    rw [← sub_eq_zero]
    revert m
    apply IsPF.eq_zero_of_int
    · simp only [finsum_flat]
      exact (IsPF.finset_sum _ _ (fun Z _ => BmR_pf cs Z X)).sub
        (((IsPF.const 1).add (IsPF.id.mul (IsPF.const _))).pow _)
    · intro n
      have h2 := c2 X hX n
      simp only [finsum_flat] at h2 ⊢
      simp only [BmR_cast]
      rw [← Rat.cast_sum, h2]
      push_cast <;> ring
  · intro Y X hY hX hYX a b
    rw [← sub_eq_zero]
    revert a b
    apply two_var
    · intro b
      simp only [finsum_flat]
      exact (TmR_pf cs ν Y X (IsPF.id.add (IsPF.const b))).sub (IsPF.finset_sum _ _ (fun Z _ =>
        (IsPF.const _).mul (TmR_pf cs ν Z X IsPF.id)))
    · intro a
      simp only [finsum_flat]
      exact (TmR_pf cs ν Y X ((IsPF.const a).add IsPF.id)).sub (IsPF.finset_sum _ _ (fun Z _ =>
        (TmR_pf cs ν Y Z IsPF.id).mul (IsPF.const _)))
    · intro a b
      have h3 := c3 Y X hY hX hYX a b
      simp only [finsum_flat] at h3 ⊢
      rw [show ((a : ℝ) + (b : ℝ)) = ((a + b : ℤ) : ℝ) by push_cast <;> ring]
      simp only [TmR_cast, h3]
      push_cast <;> ring
