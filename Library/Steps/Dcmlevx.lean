/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1c63r
public import Library.Steps.P1hochk
public import Library.Steps.P1minres

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DCMLEVX

open F1

/-- **Levelness of a doubly Cohen-Macaulay complex**, in the resolution form: over every field `K`, if `D` is doubly Cohen-Macaulay
over `K` and `dim D = n - 1`, then the last module of every minimal graded free resolution of `K[D]` over the polynomial ring in the
`N` vertex variables is `S(-N)^b`, `b = dim H~_{n-1}(D; K) ≥ 1`. -/
def DCMLEV : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [LinearOrder V] (D : Finset (Finset V)) (n : ℕ),
    P1C75F.IsDCMK K D → dim D = (n : ℤ) - 1 → P1MINRES.LASTRES K D n

end DCMLEVX

open private HXP1C63RAux.last_module from Library.Steps.P1c63r in
theorem DCMLEVX.unitProof_DCMLEVX : DCMLEVX.DCMLEV := by
  intro K _ V _ D n hD hdim
  exact P1MINRES.lastres_of_lastmod P1MINRES.minres K D n
    (HXP1C63RAux.last_module P1HOCHK.unitProof_P1HOCHK K D n hD hdim)
