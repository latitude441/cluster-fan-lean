/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base061.Flat
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base045.Main
public import Library.Base045.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FlatOpt

theorem joinF_flatten {r r' : ℕ} {s : Fin r → ℕ} {V : ∀ j, Fin (s j) → Type*} [∀ j k, LinearOrder (V j k)]
    (X : ∀ j k, Finset (Finset (V j k))) (hX : ∀ j k, IsComplex (X j k)) (e : Fin r' ≃ Σ j, Fin (s j)) :
    SimpIso (joinF fun j => joinF (X j)) (joinF fun m => X (e m).1 (e m).2) := by
  obtain ⟨U, -, hbij, hface⟩ := Flat.joinF_unflatten X hX e
  have hc1 : IsComplex (joinF fun m => X (e m).1 (e m).2) :=
    F18.JoinApi.joinF_isComplex _ (fun m => hX _ _)
  have hc2 : IsComplex (joinF fun j => joinF (X j)) :=
    F18.JoinApi.joinF_isComplex _ (fun j => F18.JoinApi.joinF_isComplex _ (hX j))
  exact F18.JoinApi.simpIso_symm_aux
    (F18.JoinApi.simpIso_of_bijOn _ _ (F18.JoinApi.face_subset_verts _ hc1) (F18.JoinApi.face_subset_verts _ hc2) U
      (fun v hv => hbij.mapsTo hv) (fun v hv v' hv' h => hbij.injOn hv hv' h) (fun w hw => hbij.surjOn hw) hface)

end FlatOpt

end F61
