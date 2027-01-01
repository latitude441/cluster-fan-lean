/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L89dcmx
public import Library.Steps.Dcmlevx

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L89LEVX

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- for every finite irreducible bicoloured
factor `Q`, both reflection choices `F`, every `w` such that `K = K(F, w)` has a vertex, every field `k` and the `n` with
`dim K = n - 1`: the last module of every minimal graded free resolution of `k[K]` over the polynomial ring in the `N` vertex variables is
`S(-N)^b`, `b = dim H~_{n-1}(K; k) ≥ 1`. -/
def L89LEV : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    (∃ v, {v} ∈ Kfw Q.cs Q.chi F w) →
      ∀ (k : Type) [Field k] (n : ℕ), dim (Kfw Q.cs Q.chi F w) = (n : ℤ) - 1 →
        P1MINRES.LASTRES k (Kfw Q.cs Q.chi F w) n

end L89LEVX

theorem L89LEVX.unitProof_L89LEVX : L89LEVX.L89LEV := by
  intro Q F w hvertex k _ n hdim
  let := F16.AtomOf.linearOrder (F16.CPFVtx Q.B)
  exact DCMLEVX.unitProof_DCMLEVX k _ _ n ((L89DCMX.unitProof_L89DCMX Q F w hvertex).1.2 k) hdim
