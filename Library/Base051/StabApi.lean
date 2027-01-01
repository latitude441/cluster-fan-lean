/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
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
public import Library.Base051.DihApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace StabApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- g = t . `g = R^k` or `S R^k`; `ι = -w₀`.  No named hypothesis. -/
theorem stab_dih [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (hrank : 2 ≤ Fintype.card B) (χ : Bicolouring cs) (k : ℕ) (s : Bool) (u v : B)
    (hg : (if s then Sphi χ else id) ((Rphi χ)^[k] (-simpleRoot u)) = -simpleRoot v) :
    ∃ t e : Bool,
      (∀ a ∈ aPos cs, (if s then Sphi χ else id) ((Rphi χ)^[k] a) =
        (if t then (if χ.colour v then fun x => Sphi χ (Rphi χ x) else Sphi χ) else id)
          ((if e then fun x => -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) x)
            else id) a)) ∧
      (if e then F16.opp cs Set.univ u = v else u = v) := by
  exact DihApi.stab_core cs hirr χ k s u v hg

end Exports

end StabApi

end F51
