/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base062.Basic
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base018.JoinApi
public import Library.Base028.MainOpt
public import Library.Base049.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F62

namespace Shared

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

/-- `δ` acts linearly on points (Mathlib has `Finsupp.mapDomain_sub`, no `_neg` form). -/
theorem mapDomain_neg' {B : Type} (δ : B → B) (y : B →₀ ℝ) :
    Finsupp.mapDomain δ (-y) = -Finsupp.mapDomain δ y := by
  rw [neg_eq_zero_sub, Finsupp.mapDomain_sub, Finsupp.mapDomain_zero, zero_sub]

/-- `δ` is a colour-preserving diagram automorphism of `Q` iff it is one of the factor
with the colours exchanged (`(!a = !b) ↔ (a = b)`). -/
theorem isColDiag_qSwap (Q : CoxFactor) (δ : Equiv.Perm Q.B) : IsColDiag Q δ ↔ IsColDiag (qSwap Q) δ := by
  unfold IsColDiag
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  exact Bool.not_inj_iff.symm

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `Φ` keeps the root. -/
theorem negPt_root (v : CPFVtx B) : (negPt v).root = v.root := rfl

/-- `Φ` negates the point. -/
theorem negPt_pt (v : CPFVtx B) : (negPt v).pt = -v.pt := rfl

/-- FT-NEG (b): `Φ` is an involution. -/
theorem negPt_negPt (v : CPFVtx B) : negPt (negPt v) = v := by
  cases v
  simp only [negPt, neg_neg]

/-- `Φ` is injective (an involution). -/
theorem negPt_injective : Function.Injective (negPt (B := B)) := by
  intro v w h
  have h2 := congrArg negPt h
  rwa [negPt_negPt, negPt_negPt] at h2

/-- `Φ ∘ u = u ∘ Φ` on every element of the vertex type (ISO's action clause). -/
theorem negPt_act (cs : CoxeterSystem M W) (u : W) (v : CPFVtx B) : negPt (act cs u v) = act cs u (negPt v) := by
  simp [negPt, act, map_neg]

theorem negPt_dact (δ : Equiv.Perm B) (v : CPFVtx B) : negPt (dact δ v) = dact δ (negPt v) := by
  simp [negPt, dact, mapDomain_neg']

/-- every node changes colour. -/
theorem swapChi_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B) :
    (swapChi χ).colour i = !χ.colour i := rfl

/-- the exchange is an involution on colourings. -/
theorem swapChi_swapChi {cs : CoxeterSystem M W} (χ : Bicolouring cs) : swapChi (swapChi χ) = χ := by
  cases χ
  simp [swapChi]

theorem swapChi_prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (swapChi χ).prod b = χ.prod (!b) := by
  unfold Bicolouring.prod
  exact Finset.noncommProd_congr (by ext i; simp [swapChi, Bool.not_eq_eq_eq_not]) (fun _ _ => rfl) _

/-- clause (i), `x'_a = -σ(c) x_a` with `c = c_b c_w`, for every finite `W`, every
bicolouring and every vector `a`: a definitional bridge, never a restatement. -/
theorem xv_swapChi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv (swapChi χ) a =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) :=
  F28.swap_xv cs (⟨χ.colour, χ.comm⟩ : F28.Bicolouring cs) a

/-- `σ(u c⁻¹) x'_a = -σ(u) x_a` with `c = c_b c_w`, for every `u ∈ W` and every vector `a`. -/
theorem act_xv_swapChi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W)
    (a : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (u * (χ.prod true * χ.prod false)⁻¹) (xv (swapChi χ) a) =
      -F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) := by
  rw [xv_swapChi, map_neg, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_inv_apply_apply]

/-- `Γ(χ') = Γ(χ)` on `Φ_{≥-1}`: -/
theorem compat_swapChi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat (swapChi χ) a b ↔ Compat χ a b :=
  F49.compat_swap cs χ (swapChi χ) (fun _ => rfl)

/-- the two cluster complexes are equal. -/
theorem gammaC_swapChi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    gammaC (swapChi χ) = gammaC χ := by
  ext f
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_right fun hf => ?_
  exact forall₂_congr fun a ha => forall₂_congr fun b hb => imp_congr_right fun _ =>
    F49.compat_swap cs χ (swapChi χ) (fun _ => rfl) a (hf ha) b (hf hb)

theorem act_mem_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W)
    (v : CPFVtx B) (hv : v ∈ verts (cpf cs χ)) : act cs u v ∈ verts (cpf cs χ) := by
  unfold verts at hv ⊢
  rw [Finset.mem_filter] at hv ⊢
  have h := F16.act_mem_cpf cs χ {v} hv.2 u
  rw [Finset.image_singleton] at h
  exact ⟨Finset.mem_biUnion.2 ⟨_, h, Finset.mem_singleton_self _⟩, h⟩

end Exports

end Shared

end F62
