/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base040.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F40.Fibre

open F1 F40

attribute [local instance high] Finset.decidableDforallFinset

section Fibre

variable {V : Type} [LinearOrder V]

theorem capLink_eq_induced [Fintype V] (Δ : Finset (Finset V)) (C τ : Finset V) :
    capLink Δ C τ = induced (link Δ τ) Cᶜ := by
  unfold capLink induced
  exact Finset.filter_congr fun σ _ => Finset.subset_compl_iff_disjoint_right.symm

theorem capFaces_eq_induced (Δ : Finset (Finset V)) (C : Finset V) (k : ℕ) :
    capFaces Δ C k = (induced Δ C).filter (fun τ => τ.card = k) := by
  ext τ
  simp [capFaces, induced, and_assoc]

theorem stage_zero_eq_capLink (Δ : Finset (Finset V)) (C : Finset V) :
    stage Δ C 0 = capLink Δ C ∅ := by
  ext s
  simp only [stage, capLink, link, Finset.mem_filter, Nat.le_zero, Finset.card_eq_zero,
    Finset.union_empty, Finset.inter_empty, Finset.disjoint_iff_inter_eq_empty]
  tauto

end Fibre

end F40.Fibre
