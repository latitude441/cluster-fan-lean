/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.IsoApiAux5
public import Library.Base051.IsoApiAux7
public import Library.Base051.IsoApiAux9
public import Library.Base051.IsoApiAux12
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

namespace IsoApiAux8

open F1 F16 F18 IsoApiAux1 IsoApiAux2 IsoApiAux5

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **ISO (a) for all ranks**: strong induction on the rank. -/
theorem iso_all (hC1 : AllC1) (hC5 : AllC5) (n : ℕ) : IsoAt hC1 hC5 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B W B₂ W₂ _ _ _ _ _ _ M M₂ cs cs₂ hirr hirr₂ χ χ₂ F hn hF
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · interval_cases n
      · exact absurd hirr.1 (by rw [not_nonempty_iff]; exact Fintype.card_eq_zero_iff.1 hn)
      · exact IsoApiAux7.iso_rank1' hirr₂ hn hF
      · exact IsoApiAux12.iso_rank2 hC1 hirr hirr₂ hn hF
    · exact IsoApiAux9.iso_step hC1 hC5 hirr hirr₂ (by omega) (by
        have := ih (n - 1) (by omega)
        rwa [hn]) hF

end IsoApiAux8

end F51
