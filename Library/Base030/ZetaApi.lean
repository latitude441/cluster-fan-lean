/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base030.Glue
public import Library.Base030.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F30

namespace ZetaApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

open Glue Shared

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `S = τ_b` on all of `V` (the label map of `S` is `Sphi`, and `Sphi = τ_b`: `Glue.tau_eq` (a)). -/
theorem zt_flabS [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (x : B →₀ ℝ) :
    Flab χ Refl.S x = tauC χ true x :=
  (tau_eq cs χ).1 x

/-- `Glue.tau_aPos` (b). -/
theorem zt_bij [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Set.BijOn (zeta χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) :=
  (tau_aPos cs χ).2.iterate (zetaExp χ)

/-- `τ_b (R a) = S (R a) = τ_w a` and `R (τ_w a) = τ_b (τ_w (τ_w a)) = τ_b a`. -/
theorem zt_k1 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, Rphi χ (tauC χ true (Rphi χ a)) = tauC χ true a := by
  intro a ha
  have h1 : tauC χ true (Rphi χ a) = tauC χ false a := by
    rw [← (tau_eq cs χ).1 (Rphi χ a)]
    exact (tau_eq cs χ).2.2.1 a ha
  rw [h1, (tau_eq cs χ).2.1 (tauC χ false a), (tau_eq cs χ).2.2.2 false a ha]

theorem zt_k2 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ j, ∀ a ∈ aPos cs, (Rphi χ)^[j] (tauC χ true ((Rphi χ)^[j] a)) = tauC χ true a := by
  intro j
  induction j with
  | zero => intro a _; rfl
  | succ j ih =>
    intro a ha
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply' (Rphi χ) j a,
      zt_k1 cs χ _ (Rphi_iterate_mem cs χ j a ha), ih a ha]

/--
for `L` even `k + k = L` and `F^ = S`; for `L` odd `k + k + 1 = L`, `F^ = SR` and `τ_b y = R (τ_w y)`. -/
theorem zt_conj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a) :
    ∀ a ∈ aPos cs, zeta χ (tauC χ true a) = tauC χ (dualF χ Refl.S).colour (zeta χ a) := by
  intro a ha
  have hy : (Rphi χ)^[zetaExp χ] a ∈ aPos cs := Rphi_iterate_mem cs χ _ a ha
  have hk := zt_k2 cs χ (zetaExp χ) a ha
  show (Rphi χ)^[zetaExp χ] (tauC χ true a) =
    tauC χ (dualF χ Refl.S).colour ((Rphi χ)^[zetaExp χ] a)
  rw [← hk, ← Function.iterate_add_apply]
  rcases Nat.mod_two_eq_zero_or_one ((χ.order + 2) / 2) with h | h
  · have hd : (dualF χ Refl.S).colour = true := by
      unfold dualF
      rw [ite_eq_left h]
      rfl
    have he : zetaExp χ + zetaExp χ = (χ.order + 2) / 2 := by
      unfold zetaExp
      rw [ite_eq_left h]
      omega
    rw [hd, he, hRL _ ((tau_aPos cs χ).1 true _ hy)]
  · have h' : ¬ ((χ.order + 2) / 2 % 2 = 0) := by omega
    have hd : (dualF χ Refl.S).colour = false := by
      unfold dualF
      rw [ite_eq_right h']
      rfl
    have he : zetaExp χ + zetaExp χ + 1 = (χ.order + 2) / 2 := by
      unfold zetaExp
      rw [ite_eq_right h']
      omega
    have hw : tauC χ false ((Rphi χ)^[zetaExp χ] a) ∈ aPos cs := (tau_aPos cs χ).1 false _ hy
    have h1 : Rphi χ (tauC χ false ((Rphi χ)^[zetaExp χ] a)) = tauC χ true ((Rphi χ)^[zetaExp χ] a) := by
      rw [(tau_eq cs χ).2.1 (tauC χ false ((Rphi χ)^[zetaExp χ] a)), (tau_eq cs χ).2.2.2 false _ hy]
    have e2 : ∀ z ∈ aPos cs, (Rphi χ)^[zetaExp χ + zetaExp χ] (Rphi χ z) = z := by
      intro z hz
      calc (Rphi χ)^[zetaExp χ + zetaExp χ] (Rphi χ z)
          = (Rphi χ)^[zetaExp χ + zetaExp χ + 1] z := by
            rw [Function.iterate_add_apply (Rphi χ) (zetaExp χ + zetaExp χ) 1 z, Function.iterate_one]
        _ = (Rphi χ)^[(χ.order + 2) / 2] z := by rw [he]
        _ = z := hRL z hz
    rw [hd, ← h1, e2 _ hw]

/-- Membership of a pair in the cluster complex, unpacked (any `DecidableEq` instance: the one of `IsFCap`'s `{r, F r}`). -/
theorem zt_mem_pair [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {inst : DecidableEq (B →₀ ℝ)} (a b : B →₀ ℝ) :
    ({a, b} : Finset (B →₀ ℝ)) ∈ gammaC χ ↔
      a ∈ aPos cs ∧ b ∈ aPos cs ∧ (a ≠ b → Compat χ a b ∧ Compat χ b a) := by
  unfold gammaC
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩
    refine ⟨ha, hb, fun hab => ⟨?_, ?_⟩⟩
    · exact hc a (Finset.mem_insert_self a {b}) b
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hab
    · exact hc b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) a
        (Finset.mem_insert_self a {b}) (Ne.symm hab)
  · rintro ⟨ha, hb, hc⟩
    refine ⟨⟨ha, hb⟩, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst hx <;> subst hy
    · exact absurd rfl hxy
    · exact (hc hxy).1
    · exact (hc (Ne.symm hxy)).2
    · exact absurd rfl hxy

/-- `R^[L - k]` inverts `ζ` on `Φ_{≥-1}` (both orders), given (hRL). -/
theorem zt_inv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a) :
    ∀ z ∈ aPos cs, zeta χ ((Rphi χ)^[(χ.order + 2) / 2 - zetaExp χ] z) = z ∧
      (Rphi χ)^[(χ.order + 2) / 2 - zetaExp χ] (zeta χ z) = z := by
  intro z hz
  have hkL : zetaExp χ ≤ (χ.order + 2) / 2 := by
    unfold zetaExp
    split_ifs <;> omega
  constructor
  · show (Rphi χ)^[zetaExp χ] ((Rphi χ)^[(χ.order + 2) / 2 - zetaExp χ] z) = z
    rw [← Function.iterate_add_apply,
      show zetaExp χ + ((χ.order + 2) / 2 - zetaExp χ) = (χ.order + 2) / 2 by omega, hRL z hz]
  · show (Rphi χ)^[(χ.order + 2) / 2 - zetaExp χ] ((Rphi χ)^[zetaExp χ] z) = z
    rw [← Function.iterate_add_apply,
      show (χ.order + 2) / 2 - zetaExp χ + zetaExp χ = (χ.order + 2) / 2 by omega, hRL z hz]

/-- satisfies zeta tau_b zeta^{-1} = tau_{F^} and maps S-caps
bijectively onto F^-caps"; relative to (hRL): `ζ` is a bijection of `Φ_{≥-1}`, `ζ τ_b = τ_{F^} ζ`
on `Φ_{≥-1}`, and `ζ` maps the S-caps bijectively onto the `F^`-caps, `ζ (F r) = F^ (ζ r)` (`F^ = dualF χ S`). "R^L = 1 on Phi_{>=-1}";
count 2.  (HSC) is not a hypothesis: -/
theorem zeta_cap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a) :
    Set.BijOn (zeta χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) ∧
      (∀ a ∈ aPos cs, zeta χ (tauC χ true a) = tauC χ (dualF χ Refl.S).colour (zeta χ a)) ∧
      (∀ r, IsFCap χ Refl.S r →
        IsFCap χ (dualF χ Refl.S) (zeta χ r) ∧ zeta χ (Flab χ Refl.S r) = Flab χ (dualF χ Refl.S) (zeta χ r)) ∧
      ∀ r', IsFCap χ (dualF χ Refl.S) r' → ∃ r, IsFCap χ Refl.S r ∧ zeta χ r = r' := by
  have hbij := zt_bij cs χ
  have hconj := zt_conj cs χ hRL
  have hinv := zt_inv cs χ hRL
  have hL : 0 < (χ.order + 2) / 2 := by omega
  refine ⟨hbij, hconj, ?_, ?_⟩
  ·
    intro r hr
    obtain ⟨hne, hmem⟩ := hr
    obtain ⟨ha, hb, hc⟩ := (zt_mem_pair cs χ _ _).1 hmem
    have hzr : zeta χ r ∈ aPos cs := hbij.mapsTo ha
    have hz : zeta χ (Flab χ Refl.S r) = Flab χ (dualF χ Refl.S) (zeta χ r) := by
      rw [zt_flabS cs χ r, flab_eq_tauC cs χ (dualF χ Refl.S) _ hzr]
      exact hconj r ha
    have hrs : r ≠ Flab χ Refl.S r := fun e => hne e.symm
    refine ⟨?_, hz⟩
    unfold IsFCap
    refine ⟨?_, ?_⟩
    · rw [← hz]
      intro h
      exact hne (hbij.injOn hb ha h)
    · rw [← hz]
      refine (zt_mem_pair cs χ _ _).2 ⟨hbij.mapsTo ha, hbij.mapsTo hb, fun _ => ⟨?_, ?_⟩⟩
      · exact (compat_iterate_iff cs χ hL hRL (zetaExp χ) ha hb).2 (hc hrs).1
      · exact (compat_iterate_iff cs χ hL hRL (zetaExp χ) hb ha).2 (hc hrs).2
  ·
    intro r' hr'
    obtain ⟨hne', hmem'⟩ := hr'
    obtain ⟨ha', hb', hc'⟩ := (zt_mem_pair cs χ _ _).1 hmem'
    have hrs' : r' ≠ Flab χ (dualF χ Refl.S) r' := fun e => hne' e.symm
    refine ⟨(Rphi χ)^[(χ.order + 2) / 2 - zetaExp χ] r', ?_, (hinv r' ha').1⟩
    have hr : (Rphi χ)^[(χ.order + 2) / 2 - zetaExp χ] r' ∈ aPos cs := Rphi_iterate_mem cs χ _ r' ha'
    have hs : Flab χ Refl.S ((Rphi χ)^[(χ.order + 2) / 2 - zetaExp χ] r') ∈ aPos cs :=
      flab_mem_aPos cs χ Refl.S _ hr
    have e1 : zeta χ (Flab χ Refl.S ((Rphi χ)^[(χ.order + 2) / 2 - zetaExp χ] r')) =
        Flab χ (dualF χ Refl.S) r' := by
      rw [zt_flabS cs χ, flab_eq_tauC cs χ (dualF χ Refl.S) r' ha', hconj _ hr, (hinv r' ha').1]
    have hFr : Flab χ Refl.S ((Rphi χ)^[(χ.order + 2) / 2 - zetaExp χ] r') =
        (Rphi χ)^[(χ.order + 2) / 2 - zetaExp χ] (Flab χ (dualF χ Refl.S) r') := by
      rw [← e1, (hinv _ hs).2]
    unfold IsFCap
    refine ⟨?_, ?_⟩
    · rw [hFr]
      intro h
      apply hne'
      have h2 := congrArg (zeta χ) h
      rwa [(hinv _ hb').1, (hinv _ ha').1] at h2
    · rw [hFr]
      refine (zt_mem_pair cs χ _ _).2 ⟨hr, Rphi_iterate_mem cs χ _ _ hb', fun _ => ⟨?_, ?_⟩⟩
      · exact (compat_iterate_iff cs χ hL hRL _ ha' hb').2 (hc' hrs').1
      · exact (compat_iterate_iff cs χ hL hRL _ hb' ha').2 (hc' hrs').2

end Exports

end ZetaApi

end F30
