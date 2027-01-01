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

namespace VocApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

open Glue Shared

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `gammaC` is a classical `filter`, so its instances are matched by `simp`, never re-synthesized. -/
theorem voc_mem_gammaC_iff [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) :
    f ∈ gammaC χ ↔ f ⊆ aPos cs ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := by
  unfold gammaC
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- {r, Fr}, r != Fr, compatible (then r, Fr are not in
-Pi_X, so both signs are -1)"; count 0): an F-cap is an `F`-orbit of size 2 inside `Φ_{≥-1}`, both members outside `A_F`. -/
theorem fcap_orbit [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (r : B →₀ ℝ)
    (hr : IsFCap χ F r) :
    r ∈ aPos cs ∧ Flab χ F (Flab χ F r) = r ∧ IsFCap χ F (Flab χ F r) ∧
      r ∉ Aset χ (Equiv.refl B) F ∧ Flab χ F r ∉ Aset χ (Equiv.refl B) F := by
  -- `IsFCap`'s pair `{r, F r}` carries the classical `DecidableEq` instance of its definition (`open Classical in`):
  -- `classical` makes the `insert` lemmas below synthesize that same instance.
  classical
  obtain ⟨hne, hmem⟩ := hr
  have hsub := ((voc_mem_gammaC_iff χ _).1 hmem).1
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
  obtain ⟨hr0, -⟩ := hsub
  have hFF : Flab χ F (Flab χ F r) = r := flab_flab cs χ F r hr0
  have hA : r ∉ Aset χ (Equiv.refl B) F := fun h => hne (flab_of_mem_Aset cs χ F r h)
  have hFA : Flab χ F r ∉ Aset χ (Equiv.refl B) F := by
    intro h
    have h2 := flab_of_mem_Aset cs χ F (Flab χ F r) h
    rw [hFF] at h2
    exact hne h2.symm
  refine ⟨hr0, hFF, ?_, hA, hFA⟩
  unfold IsFCap
  rw [hFF]
  refine ⟨fun h => hne h.symm, ?_⟩
  rw [Finset.pair_comm]
  exact hmem

/-- count 0): for every `v ∈ V`, `x_{c_b v} = -c_w x_v` and `x_{c_w v} = -c_w c_b c_w x_v`. -/
theorem x_comm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) ∧
      xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true * χ.prod false) (xv χ v) := by
  have hb : (χ.prod true)⁻¹ = χ.prod true := inv_eq_of_mul_eq_one_right (prod_mul_self cs χ true)
  have hw : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_right (prod_mul_self cs χ false)
  have hE : (χ.prod true * χ.prod false)⁻¹ * χ.prod false = χ.prod false * χ.prod true * χ.prod false := by
    rw [mul_inv_rev, hb, hw]
  refine ⟨xv_cb cs χ v, ?_⟩
  rw [xv_cw cs χ v, hE]

/-- x_Fr = -c_w x_r, d = (1 + c_w) x_r, s = (1 - c_w)
x_r ... For SR: x_Fr = -r_Y x_r with r_Y := c_w c_b c_w, d = (1 + r_Y) x_r, s = (1 - r_Y) x_r"; count 0):
`d = x_r + E x_r`, `s = x_r - E x_r` with `E = c_w` for `S` and `E = c_w c_b c_w` for `SR`. -/
theorem cap_lines [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ r, IsFCap χ Refl.S r →
      dCap χ Refl.S r = xv χ r + CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ r) ∧
        sCap χ Refl.S r = xv χ r - CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ r)) ∧
      ∀ r, IsFCap χ Refl.SR r →
        dCap χ Refl.SR r = xv χ r +
            CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true * χ.prod false) (xv χ r) ∧
          sCap χ Refl.SR r = xv χ r -
            CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true * χ.prod false) (xv χ r) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨h1, -, -, hA, -⟩ := fcap_orbit cs χ Refl.S r hr
    have hF : Flab χ Refl.S r = CoxeterSystem.geometricRepresentation cs (χ.prod true) r :=
      flab_linear cs χ Refl.S r h1 hA
    unfold dCap sCap
    rw [hF, (x_comm cs χ r).1]
    exact ⟨sub_neg_eq_add _ _, (sub_eq_add_neg _ _).symm⟩
  · obtain ⟨h1, -, -, hA, -⟩ := fcap_orbit cs χ Refl.SR r hr
    have hF : Flab χ Refl.SR r = CoxeterSystem.geometricRepresentation cs (χ.prod false) r :=
      flab_linear cs χ Refl.SR r h1 hA
    unfold dCap sCap
    rw [hF, (x_comm cs χ r).2]
    exact ⟨sub_neg_eq_add _ _, (sub_eq_add_neg _ _).symm⟩

end Exports

end VocApi

end F30
