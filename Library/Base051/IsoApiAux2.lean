/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.IsoApiAux1
public import Library.Base051.Base
public import Library.Base051.DihApi
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace IsoApiAux2

open F1 F16 F18 IsoApiAux1

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Dih

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-- `S^s R^k` (an element of `Dih`) as a function on vectors. -/
noncomputable def dihFn {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) (s : Bool) (a : B →₀ ℝ) : B →₀ ℝ :=
  (if s then Sphi χ else id) ((Rphi χ)^[k] a)

theorem dihFn_apply {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) (s : Bool) (a : B →₀ ℝ) :
    dihFn χ k s a = (if s then Sphi χ else id) ((Rphi χ)^[k] a) := rfl

theorem rphi_iter_bijOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    Set.BijOn ((Rphi χ)^[k]) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  induction k with
  | zero => simpa using Set.bijOn_id (aPos cs : Set (B →₀ ℝ))
  | succ k ih =>
    rw [Function.iterate_succ]
    exact ih.comp (F47.Shared.rphi_bijOn cs χ)

theorem sphi_bijOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Set.BijOn (Sphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) :=
  Set.InvOn.bijOn
    ⟨fun _ ha => F47.Shared.sphi_sphi cs χ (Finset.mem_coe.1 ha),
      fun _ ha => F47.Shared.sphi_sphi cs χ (Finset.mem_coe.1 ha)⟩
    (fun _ ha => Finset.mem_coe.2 (F47.Shared.sphi_mem_aPos cs χ (Finset.mem_coe.1 ha)))
    (fun _ ha => Finset.mem_coe.2 (F47.Shared.sphi_mem_aPos cs χ (Finset.mem_coe.1 ha)))

theorem dihFn_bijOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (s : Bool) :
    Set.BijOn (dihFn χ k s) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  cases s
  · have h0 : dihFn χ k false = (Rphi χ)^[k] := by funext a; rfl
    rw [h0]
    exact rphi_iter_bijOn cs χ k
  · have : dihFn χ k true = Sphi χ ∘ (Rphi χ)^[k] := by funext a; rfl
    rw [this]
    exact (sphi_bijOn cs χ).comp (rphi_iter_bijOn cs χ k)

end Dih

section Comp

variable {B W B₂ W₂ B₃ W₃ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂] [Group W₃] {M₃ : CoxeterMatrix B₃} [Fintype B₃] [Finite W₃]
  {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂} {cs₃ : CoxeterSystem M₃ W₃}
  {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂} {χ₃ : Bicolouring cs₃}
  {F : (B →₀ ℝ) → (B₂ →₀ ℝ)} {G : (B₂ →₀ ℝ) → (B₃ →₀ ℝ)}

open Classical in
/-- Isomorphisms of cluster complexes compose. -/
theorem giso_comp (h₁ : GIso χ χ₂ F) (h₂ : GIso χ₂ χ₃ G) : GIso χ χ₃ (G ∘ F) := by
  refine ⟨h₂.1.comp h₁.1, fun f hf => ?_⟩
  have hsub : f.image F ⊆ aPos cs₂ := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h₁.1.mapsTo (hf hx)
  rw [h₁.2 f hf, h₂.2 _ hsub, Finset.image_image]

end Comp

section DihGIso

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
  {cs : CoxeterSystem M W}

open Classical in

theorem dihFn_giso (hirr : IsIrreducible M) {χ : Bicolouring cs} (hC1 : CompatC1 χ) (k : ℕ) (s : Bool) :
    GIso χ χ (dihFn χ k s) := by
  refine ⟨dihFn_bijOn cs χ k s, fun f hf => ?_⟩
  exact F51.DihApi.gamma_dih cs hirr χ hC1 k s f hf

end DihGIso

end IsoApiAux2

end F51
