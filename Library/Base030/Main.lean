/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base030.Basic
public import Library.Base030.Glue
public import Library.Base030.Shared
public import Library.Base030.VocApi
public import Library.Base030.ZetaApi
public import Library.Base030.SwapApi
public import Library.Base030.MexApi
public import Library.Base030.DcncApi
public import Library.Base030.DcncCapApi
public import Library.Base030.AsideApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F30

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- {r, Fr}, r != Fr, compatible (then r, Fr are not in
-Pi_X, so both signs are -1)"; count 0): an F-cap is an `F`-orbit of size 2 inside `Φ_{≥-1}`, both members outside `A_F`. -/
theorem fcap_orbit [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (r : B →₀ ℝ)
    (hr : IsFCap χ F r) :
    r ∈ aPos cs ∧ Flab χ F (Flab χ F r) = r ∧ IsFCap χ F (Flab χ F r) ∧
      r ∉ Aset χ (Equiv.refl B) F ∧ Flab χ F r ∉ Aset χ (Equiv.refl B) F := by
  exact VocApi.fcap_orbit cs χ F r hr

/-- count 0): for every `v ∈ V`, `x_{c_b v} = -c_w x_v` and `x_{c_w v} = -c_w c_b c_w x_v`. -/
theorem x_comm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) ∧
      xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true * χ.prod false) (xv χ v) := by
  exact VocApi.x_comm cs χ v

/-- x_Fr = -c_w x_r, d = (1 + c_w) x_r, s = (1 - c_w)
x_r ... For SR: x_Fr = -r_Y x_r with r_Y := c_w c_b c_w, d = (1 + r_Y) x_r, s = (1 - r_Y) x_r"; count 0):
`d = x_r + E x_r`, `s = x_r - E x_r` with `E = c_w` for `S` and `E = c_w c_b c_w` for `SR`. -/
theorem cap_lines [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ r, IsFCap χ Refl.S r →
      dCap χ Refl.S r = xv χ r + CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ r) ∧
        sCap χ Refl.S r = xv χ r - CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ r)) ∧
      ∀ r, IsFCap χ Refl.SR r →
        dCap χ Refl.SR r = xv χ r +
            CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true * χ.prod false) (xv χ r) ∧
          sCap χ Refl.SR r = xv χ r -
            CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true * χ.prod false) (xv χ r) := by
  exact VocApi.cap_lines cs χ

/-- satisfies zeta tau_b zeta^{-1} = tau_{F^} and maps S-caps
bijectively onto F^-caps"; relative to (hRL): `ζ` is a bijection of `Φ_{≥-1}`, `ζ τ_b = τ_{F^} ζ`
on `Φ_{≥-1}`, and `ζ` maps the S-caps bijectively onto the `F^`-caps, `ζ (F r) = F^ (ζ r)` (`F^ = dualF χ S`). "R^L = 1 on Phi_{>=-1}";
count 2.  (HSC) is not a hypothesis: -/
theorem zeta_cap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a) :
    Set.BijOn (zeta χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) ∧
      (∀ a ∈ aPos cs, zeta χ (tauC χ true a) = tauC χ (dualF χ Refl.S).colour (zeta χ a)) ∧
      (∀ r, IsFCap χ Refl.S r →
        IsFCap χ (dualF χ Refl.S) (zeta χ r) ∧ zeta χ (Flab χ Refl.S r) = Flab χ (dualF χ Refl.S) (zeta χ r)) ∧
      ∀ r', IsFCap χ (dualF χ Refl.S) r' → ∃ r, IsFCap χ Refl.S r ∧ zeta χ r = r' := by
  exact ZetaApi.zeta_cap cs χ hRL

/-- count 0):
the S-caps of `χ.swap` are the SR-caps of `χ`, and `(d', s') = -c (d, s)`.  (HSC) is not a hypothesis: -/
theorem swap_col_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ r, IsFCap χ.swap Refl.S r ↔ IsFCap χ Refl.SR r) ∧
      ∀ r, IsFCap χ Refl.SR r →
        dCap χ.swap Refl.S r =
            -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (dCap χ Refl.SR r) ∧
          sCap χ.swap Refl.S r =
            -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (sCap χ Refl.SR r) := by
  exact SwapApi.swap_col_cpf cs χ

/-- no named hypothesis: for `W` irreducible with `-1 ∈ W`,
`U_A(F, w) ≠ ∅ ↔ U_B(F^, -w) ≠ ∅`. -/
theorem m_ex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) (F : Refl) (w : W) :
    (UA cs χ F w).Nonempty ↔ (UB cs χ (dualF χ F) (longest cs Set.univ * w)).Nonempty := by
  exact MexApi.m_ex cs hirr χ hneg F w

/-- hence K(F^, -w) is capped <=> K(F, w) is capped, for every w in W"; the line statement for every S-cap and the
CapLin equivalence for both `F`. "ONE-A: every path contains exactly one
negative simple root" (a path = a `⟨τ_b, τ_w⟩`-orbit = `tauOrbit`), count 2.  (HSC) is not a hypothesis: -/
theorem dual_cap_nc [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v)
    (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a)
    (hROT : ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ a) :
    (∀ r, IsFCap χ Refl.S r → ∃ g : W,
      (∃ t : ℝ, t ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g (dCap χ Refl.S r) =
        t • sCap χ (dualF χ Refl.S) (zeta χ r)) ∧
      (∃ t : ℝ, t ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs g (sCap χ Refl.S r) =
        t • dCap χ (dualF χ Refl.S) (zeta χ r))) ∧
      ∀ (F : Refl) (w : W), CapLin cs χ (dualF χ F) (longest cs Set.univ * w) ↔ CapLin cs χ F w := by
  exact ⟨DcncApi.dcnc_lines cs hirr χ hneg hRL hROT, DcncCapApi.dcnc_caplin cs hirr χ hneg hRL hROT⟩

open Classical in
/-- `x` of colour X, `a` of colour Y, `m_xa ≠ 2`,
`x, a ∈ K`, no Y node of `K - a` adjacent to `x`, `V_{K-a}^⊥ ⊆ Fix(w')`, `α_x ∈ Fix(-w')`. "either (i) a cap
pair {r, Fr} with [r : alpha_i] = [Fr : alpha_i] = 0 for i in X - x, or (ii) a B root b (F b = b, sign -1, b != -alpha_x) with
[b : alpha_i] = 0 for i in X - x". "(1 - c) d(c) = c -
Fc.  For Y nodes k: (alpha_k, d) = (alpha_k, c) (S); (alpha_k, c_w d) = -(alpha_k, c) (SR); "alpha_i and -alpha_i are incompatible" (gammaC form). -/
theorem a_side_1 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (x a : B) (K : Set B) (w' : W)
    (hEX : (∃ r, IsFCap χ F r ∧ ∀ i, χ.colour i = !F.colour → i ≠ x → r i = 0 ∧ (Flab χ F r) i = 0) ∨
      ∃ b, IsBRoot χ F b ∧ b ≠ -simpleRoot x ∧ ∀ i, χ.colour i = !F.colour → i ≠ x → b i = 0)
    (hDP : (∀ (χ' : Bicolouring cs) (r : B →₀ ℝ), IsFCap χ' Refl.S r →
        dCap χ' Refl.S r - CoxeterSystem.geometricRepresentation cs (χ'.prod true * χ'.prod false) (dCap χ' Refl.S r) =
            r - Flab χ' Refl.S r ∧
          (∀ k, χ'.colour k = true → CoxeterMatrix.geometricForm M (simpleRoot k) (dCap χ' Refl.S r) =
            CoxeterMatrix.geometricForm M (simpleRoot k) r) ∧
          ∀ j, χ'.colour j = false → CoxeterMatrix.geometricForm M (simpleRoot j) (dCap χ' Refl.S r) = 0) ∧
      ∀ (χ' : Bicolouring cs) (r : B →₀ ℝ), IsFCap χ' Refl.SR r →
        dCap χ' Refl.SR r - CoxeterSystem.geometricRepresentation cs (χ'.prod true * χ'.prod false) (dCap χ' Refl.SR r) =
            r - Flab χ' Refl.SR r ∧
          ∀ k, χ'.colour k = false → CoxeterMatrix.geometricForm M (simpleRoot k)
              (CoxeterSystem.geometricRepresentation cs (χ'.prod false) (dCap χ' Refl.SR r)) =
            -CoxeterMatrix.geometricForm M (simpleRoot k) r)
    (hPAIR : ∀ k, ({simpleRoot k, -simpleRoot k} : Finset (B →₀ ℝ)) ∉ gammaC χ)
    (hx : χ.colour x = !F.colour) (ha : χ.colour a = F.colour) (hxa : M x a ≠ 2) (hxK : x ∈ K) (haK : a ∈ K)
    (hK1 : ∀ k ∈ K, k ≠ a → χ.colour k = F.colour → M x k = 2)
    (hK2 : ∀ v, (∀ j ∈ K, j ≠ a → CoxeterMatrix.geometricForm M (simpleRoot j) v = 0) →
      CoxeterSystem.geometricRepresentation cs w' v = v)
    (hK3 : CoxeterSystem.geometricRepresentation cs w' (simpleRoot x) = -simpleRoot x) :
    CapLin cs χ F w' ∨ ∃ v ∈ UB cs χ F w', ∃ t : ℝ, v.pt = t • simpleRoot x := by
  exact AsideApi.a_side_1 cs χ F x a K w' hEX hDP hPAIR hx ha hxa hxK haK hK1 hK2 hK3

end CORE

end F30
