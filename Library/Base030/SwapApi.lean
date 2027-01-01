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

namespace SwapApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

open Glue Shared

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- given a period `p > 0` of `Rphi χ` on `Φ_{≥-1}`, every iterate of `Rphi χ.swap` agrees there
with an iterate of `Rphi χ`: `(Rphi χ.swap)^[k] = (Rphi χ)^[p k - k]` on `Φ_{≥-1}` (`Rphi χ.swap` undoes `Rphi χ`,
`Shared.swap_iterate_left_inv`, and `(Rphi χ)^[k] ∘ (Rphi χ)^[p k - k] = (Rphi χ)^[p k] = id` there). -/
theorem swapc_iterate_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {p : ℕ}
    (hp : 0 < p) (hper : ∀ a ∈ aPos cs, (Rphi χ)^[p] a = a) :
    ∀ k, ∀ c ∈ aPos cs, (Rphi χ.swap)^[k] c = (Rphi χ)^[p * k - k] c := by
  intro k c hc
  have hk : k ≤ p * k := Nat.le_mul_of_pos_left k hp
  have hy : (Rphi χ)^[p * k - k] c ∈ aPos cs := Shared.Rphi_iterate_mem cs χ (p * k - k) c hc
  have h1 : (Rphi χ)^[k] ((Rphi χ)^[p * k - k] c) = c := by
    rw [← Function.iterate_add_apply]
    have e : k + (p * k - k) = p * k := by omega
    rw [e]
    exact Shared.iterate_mul_period cs χ hper k c hc
  have h2 := Shared.swap_iterate_left_inv cs χ k _ hy
  rw [h1] at h2
  exact h2

theorem swapc_mem_filter {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ s.filter p ↔ a ∈ s ∧ p a :=
  Finset.mem_filter

theorem swapc_mem_insert_self {α : Type*} {inst : DecidableEq α} (a : α) (s : Finset α) : a ∈ insert a s :=
  Finset.mem_insert_self a s

/-- a face of the cluster complex is a subset of `Φ_{≥-1}`. -/
theorem swapc_subset_aPos [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) : f ⊆ aPos cs := by
  unfold gammaC at hf
  rw [swapc_mem_filter, Finset.mem_powerset] at hf
  exact hf.1

/-- an `F`-cap lies in `Φ_{≥-1}`. -/
theorem swapc_fcap_mem [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl)
    {r : B →₀ ℝ} (hr : IsFCap χ F r) : r ∈ aPos cs := by
  obtain ⟨_, hmem⟩ := hr
  exact swapc_subset_aPos χ hmem (swapc_mem_insert_self r _)

/-- here: `Rphi χ.swap` undoes `Rphi χ` on `Φ_{≥-1}`,
`Shared.swap_Rphi_Rphi`, and `Rphi χ` has a period there, `Glue.Rphi_periodic`. -/
theorem swap_compat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, (Compat χ.swap a b ↔ Compat χ a b) := by
  obtain ⟨p, hp, hper⟩ := Glue.Rphi_periodic cs χ
  obtain ⟨p', hp', hper'⟩ := Glue.Rphi_periodic cs χ.swap
  have key := swapc_iterate_eq cs χ hp hper
  have key' := swapc_iterate_eq cs χ.swap hp' hper'
  rw [Shared.swap_swap] at key'
  intro a ha b hb
  constructor
  · rintro ⟨k, i, h1, h2⟩
    refine ⟨p * k - k, i, ?_, ?_⟩
    · rw [← key k a ha]
      exact h1
    · rw [← key k b hb]
      exact h2
  · rintro ⟨m, i, h1, h2⟩
    refine ⟨p' * m - m, i, ?_, ?_⟩
    · rw [← key' m a ha]
      exact h1
    · rw [← key' m b hb]
      exact h2

/-- the cluster complex does not depend on the colouring. -/
theorem swap_gammaC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    gammaC χ.swap = gammaC χ := by
  ext f
  unfold gammaC
  rw [swapc_mem_filter, swapc_mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨hf, fun a ha b hb hab => (swap_compat cs χ a (hf ha) b (hf hb)).1 (h a ha b hb hab)⟩
  · rintro ⟨hf, h⟩
    exact ⟨hf, fun a ha b hb hab => (swap_compat cs χ a (hf ha) b (hf hb)).2 (h a ha b hb hab)⟩

/-- count 0):
the S-caps of `χ.swap` are the SR-caps of `χ`, and `(d', s') = -c (d, s)`.  (HSC) is not a hypothesis: -/
theorem swap_col_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ r, IsFCap χ.swap Refl.S r ↔ IsFCap χ Refl.SR r) ∧
      ∀ r, IsFCap χ Refl.SR r →
        dCap χ.swap Refl.S r =
            -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (dCap χ Refl.SR r) ∧
          sCap χ.swap Refl.S r =
            -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (sCap χ Refl.SR r) := by
  refine ⟨fun r => ⟨fun hr => ?_, fun hr => ?_⟩, fun r hr => ?_⟩
  · -- an S-cap of `χ.swap` is an SR-cap of `χ`
    have hr0 : r ∈ aPos cs := swapc_fcap_mem χ.swap Refl.S hr
    obtain ⟨hne, hmem⟩ := hr
    rw [Shared.swap_flab_S cs χ r hr0] at hne
    rw [swap_gammaC cs χ, Shared.swap_flab_S cs χ r hr0] at hmem
    exact ⟨hne, hmem⟩
  · -- an SR-cap of `χ` is an S-cap of `χ.swap`
    have hr0 : r ∈ aPos cs := swapc_fcap_mem χ Refl.SR hr
    obtain ⟨hne, hmem⟩ := hr
    unfold IsFCap
    rw [swap_gammaC cs χ, Shared.swap_flab_S cs χ r hr0]
    exact ⟨hne, hmem⟩
  · -- `(d', s') = -c (d, s)`: `x' = -c x` (`Shared.swap_xv`) and linearity of `σ(c)`
    have hr0 : r ∈ aPos cs := swapc_fcap_mem χ Refl.SR hr
    unfold dCap sCap
    rw [Shared.swap_flab_S cs χ r hr0, Shared.swap_xv cs χ r, Shared.swap_xv cs χ (Flab χ Refl.SR r)]
    constructor
    · rw [map_sub]
      abel
    · rw [map_add]
      abel

end Exports

end SwapApi

end F30
