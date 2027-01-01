/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Stabunivskel
public import Library.Stab.B94main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The end statements from the one hypothesis that the spherical twist exists in each simple object. -/

namespace FINAL

theorem final_of_twists.{w} (h : ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], SKEL.Dyn B → SKEL.K8a B) :
    HEADLINE ∧ UNIT_STABZ ∧ UNIT_STABCOV ∧ UNIT_STABUC_ABC ∧ UNIT_STABUC.{w} :=
  final₂_of (fun B _ _ _ _ hB => SKEL.br94q_of_twists hB (h B hB)) (fun B _ _ _ _ hB => (SKEL.nodes hB (h B hB)).sc)

end FINAL
