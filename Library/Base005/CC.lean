/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base005.Defs
public import Library.Base001.Main
public import Library.Base002.JoinLinks

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F5.CC

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- (suggested): lower vanishing is a property of the dimension and the homology modules. -/
theorem lowerVanishing_of_homIso {V' : Type} [LinearOrder V'] (K : Finset (Finset V))
    (L : Finset (Finset V')) (h : HomIso L K) (hK : LowerVanishing K) : LowerVanishing L := by
  intro i hi
  have hi' : i < dim K := by rw [← h.1]; exact hi
  obtain ⟨e⟩ := h.2 i
  have := hK i hi'
  exact e.toEquiv.subsingleton

/-- Auxiliary statement. -/
theorem homology_subsingleton_of_isEmpty (Δ : Finset (Finset V)) (n : ℤ) [IsEmpty (faces Δ n)] :
    Subsingleton (homology Δ n) := by
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  congr 1
  apply Subtype.ext
  funext x
  exact isEmptyElim x

omit [LinearOrder V] in
/-- `dim {∅} = -1`. -/
theorem dim_singleton_empty : dim ({∅} : Finset (Finset V)) = -1 := by
  simp [dim]

/-- (suggested): `{∅}` is a complex with lower vanishing (on any vertex type). -/
theorem empty_complex_lowerVanishing :
    IsComplex ({∅} : Finset (Finset V)) ∧ LowerVanishing ({∅} : Finset (Finset V)) := by
  refine ⟨⟨Finset.mem_singleton_self _, ?_⟩, ?_⟩
  · intro s hs t ht
    rw [Finset.mem_singleton] at hs ⊢
    subst hs
    exact Finset.subset_empty.1 ht
  · intro i hi
    rw [dim_singleton_empty] at hi
    have := F1.Sphere.isEmpty_faces_of_lt ({∅} : Finset (Finset V)) i hi
    exact homology_subsingleton_of_isEmpty _ _

theorem closure' (hJ : JoinLVProp)
    (P : ∀ (V : Type) [LinearOrder V] [Fintype V], Finset (Finset V) → Prop)
    (hP : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)),
      P V Δ → IsComplex Δ ∧ LowerVanishing Δ) :
    ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)),
      JoinClosure P V Δ → IsComplex Δ ∧ LowerVanishing Δ := by
  intro V _ _ Δ h
  induction h with
  | ofP Δ hp => exact hP _ Δ hp
  | empty => exact empty_complex_lowerVanishing
  | joinMem K L _ _ ihK ihL =>
    exact ⟨F2.JoinLinks.isComplex_join' K L ihK.1 ihL.1, hJ K L ihK.1 ihL.1 ihK.2 ihL.2⟩
  | isoMem K L _ hL hiso ih => exact ⟨hL, lowerVanishing_of_homIso K L hiso ih.2⟩

theorem criterion' (hJ : JoinLVProp)
    (P : ∀ (V : Type) [LinearOrder V] [Fintype V], Finset (Finset V) → Prop)
    (hP : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)),
      P V Δ → IsComplex Δ ∧ LowerVanishing Δ)
    (hlink : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ →
      ∀ s ∈ Δ, s.Nonempty → ∃ (W : Type) (_ : LinearOrder W) (_ : Fintype W)
        (Γ : Finset (Finset W)), JoinClosure P W Γ ∧ HomIso (link Δ s) Γ) :
    ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ → IsCM Δ := by
  intro V _ _ Δ hp
  refine ⟨(hP _ Δ hp).1, fun s hs i hi => ?_⟩
  by_cases hne : s = ∅
  · subst hne
    rw [F1.Sphere.link_empty] at hi ⊢
    exact (hP _ Δ hp).2 i hi
  · obtain ⟨W, _, _, Γ, hΓ, hiso⟩ :=
      hlink V Δ hp s hs (Finset.nonempty_iff_ne_empty.2 hne)
    exact lowerVanishing_of_homIso Γ (link Δ s) hiso (closure' hJ P hP W Γ hΓ).2 i hi

theorem converse' (Δ : Finset (Finset V)) (h : IsCM Δ) : IsComplex Δ ∧ LowerVanishing Δ := by
  refine ⟨h.1, fun i hi => ?_⟩
  have h0 := h.2 ∅ h.1.1 i
  rw [F1.Sphere.link_empty] at h0
  exact h0 hi

end F5.CC
