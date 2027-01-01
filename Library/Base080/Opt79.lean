/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base080.Basic
public import Library.Tools079.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F80.Opt79

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx79 : F79.HX79 := by
  unfold F79.HX79
  exact ⟨@HXT79.rays_det, @HXT79.prod_det_map, @HXT79.prod_det_basis, @HXT79.det_update_eq, @HXT79.coord_neg_of_det_mul_neg⟩

end F80.Opt79
