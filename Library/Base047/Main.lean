/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base047.Basic
public import Library.Base047.Shared
public import Library.Base047.DiagApi
public import Library.Base047.CpfDiagApi
public import Library.Base047.BlkApi
public import Library.Base047.ResApi
public import Library.Base047.HalfApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F47

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `c_b` maps `Π^(i)` onto
`Π^(h+2-i)` (`1 ≤ i ≤ h + 1`), `c_w` maps `Π^(i)` onto `Π^(h-i)` (`i ≤ h`), and `S` maps `Π^(i)` onto
`Π^((h+2-i) mod (h+2))` (`i ≤ h + 1`). -/
theorem blocks_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    (∀ i, 1 ≤ i → i ≤ χ.order + 1 →
        ⇑(F16.CoxeterSystem.geometricRepresentation cs (χ.prod true)) '' lev χ i = lev χ (χ.order + 2 - i)) ∧
      (∀ i, i ≤ χ.order →
        ⇑(F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)) '' lev χ i = lev χ (χ.order - i)) ∧
      ∀ i, i ≤ χ.order + 1 → Sphi χ '' lev χ i = lev χ ((χ.order + 2 - i) % (χ.order + 2)) := by
  exact BlkApi.blocks_lev cs χ hL

open Classical in
/-- "delta
... preserves every block Pi^(i)"; -/
theorem diag_gamma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) :
    (∀ i, Finsupp.mapDomain δ '' lev χ i = lev χ i) ∧
      (gammaC χ).image (fun f => f.image (Finsupp.mapDomain δ)) = gammaC χ := by
  exact DiagApi.diag_gamma cs χ δ hδM hδc

/-- "delta x_a = x_{delta a} ... Define delta on X by (a, y) -> (delta a, delta y) ... It is a simplicial
automorphism, delta o u = delta(u) o delta": for a colour-preserving diagram automorphism `δ`:  Route: the `φ` clause by induction over the generators with
`lemma0_comm`'s `s_i` clause. -/
theorem diag_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) :
    (∀ a, Finsupp.mapDomain δ (xv χ a) = xv χ (Finsupp.mapDomain δ a)) ∧
      IsSimpAut (cpf cs χ) (dact δ) ∧
      ∀ φ : W →* W, (∀ i, φ (cs.simple i) = cs.simple (δ i)) →
        ∀ (u : W) (v : CPFVtx B), dact δ (act cs u v) = act cs (φ u) (dact δ v) := by
  exact CpfDiagApi.diag_cpf cs χ δ hδM hδc

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- maps Phi(J)_{>=-1} into
itself and there equals prod_k S_{J_k} (resp. prod_k S_{J_k} R_{J_k})"; `e` maps `Φ_{≥-1}(Q)` into `Φ_{≥-1}(W)`, and there `F_std` is `Q`'s own `S` (`b = false`). -/
theorem res_factor [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Q : CoxFactor)
    (e : Q.B → B) (he : Function.Injective e) (hM : ∀ i i', Q.M i i' = M (e i) (e i'))
    (hc : ∀ i, Q.chi.colour i = χ.colour (e i)) (b : Bool) (J0 : Set B) (hJ0 : ∀ j ∈ J0, χ.colour j = b)
    (hdisj : ∀ i, e i ∉ J0) (hsep : ∀ i, ∀ j, j ∉ J0 → j ∉ Set.range e → M (e i) j = 2) :
    ∀ a ∈ aPos Q.cs, Finsupp.mapDomain e a ∈ aPos cs ∧
      (b = false → Sphi χ (Finsupp.mapDomain e a) = Finsupp.mapDomain e (Sphi Q.chi a)) ∧
      (b = true →
        Sphi χ (Rphi χ (Finsupp.mapDomain e a)) = Finsupp.mapDomain e (Sphi Q.chi (Rphi Q.chi a))) := by
  exact ResApi.res_factor cs χ Q e he hM hc b J0 hJ0 hdisj hsep

theorem rhalf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) (heven : Even χ.order) :
    ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a =
      -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a) := by
  exact HalfApi.rhalf cs hirr χ hL heven

end CORE2

end F47
