/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base051.P3Api
public import Library.Base051.HalfApi
public import Library.Base051.MaxConjApi
public import Library.Base051.XwApi
public import Library.Base051.NjApi
public import Library.Base051.IsoApi
public import Library.Base051.DihApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every finite irreducible `W`
and every bicolouring, `ι = -w₀` equals `R^{(h+2)/2}` on `Φ_{≥-1}` when `h` is even, and `S R^{(h+3)/2}` (`= τ_w R^{(h+1)/2}`)
when `h` is odd. -/
theorem half_gamma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (Even χ.order → ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a =
        -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a)) ∧
      (Odd χ.order → ∀ a ∈ aPos cs, Sphi χ ((Rphi χ)^[(χ.order + 3) / 2] a) =
        -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a)) := by
  exact HalfApi.half_gamma cs hirr χ

/-- for every finite irreducible `W` and `k, j`, `W_{S-k}` and `W_{S-j}` are conjugate iff
`j = k` or `j = ι k` (`ι = opp cs Set.univ`, `σ(w₀) α_k = -α_{ι k}`). -/
theorem maxconj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (k j : B) :
    (∃ q : W, (F16.parabolic cs {k}ᶜ).map (MulAut.conj q).toMonoidHom = F16.parabolic cs {j}ᶜ) ↔
      (j = k ∨ j = F16.opp cs Set.univ k) := by
  exact MaxConjApi.maxconj cs hirr k j

open Classical in
/-- for every finite
irreducible `W` of rank `≥ 2` and every bicolouring (`c = c_b c_w`, `x_a = (1 - c)⁻¹ a`): `x_{c_b a} = -c_w x_a`,
`x_{c_w a} = -c_w c_b c_w x_a`; `x_{-α_i} = -ω_i/2` (`i` black) and `c_w x_{-α_i} = ω_i/2` (`i` white), written with
`B(α_j, ω_i) = δ_ij`; `Stab(x_{-α_i})` is `W_{S-i}` (black) or `c_w W_{S-i} c_w` (white); and the conjugacy class of
`Stab(x_a)` is constant along `S` and `R` (the generators of `Dih`) on `Φ_{≥-1}`. -/
theorem xw [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (hrank : 2 ≤ Fintype.card B)
    (χ : Bicolouring cs) :
    (∀ a, xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) a) =
        -(F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a))) ∧
      (∀ a, xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) =
        -(F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true * χ.prod false) (xv χ a))) ∧
      (∀ i j, χ.colour i = true →
        F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ (-simpleRoot i)) = if j = i then -1 / 2 else 0) ∧
      (∀ i j, χ.colour i = false →
        F16.CoxeterMatrix.geometricForm M (simpleRoot j)
            (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (-simpleRoot i))) =
          if j = i then 1 / 2 else 0) ∧
      (∀ (i : B) (w : W),
        F16.CoxeterSystem.geometricRepresentation cs w (xv χ (-simpleRoot i)) = xv χ (-simpleRoot i) ↔
          (if χ.colour i then w else χ.prod false * w * χ.prod false) ∈ F16.parabolic cs {i}ᶜ) ∧
      ∀ a ∈ aPos cs,
        (∃ q : W, ∀ w : W,
          F16.CoxeterSystem.geometricRepresentation cs w (xv χ (Sphi χ a)) = xv χ (Sphi χ a) ↔
            F16.CoxeterSystem.geometricRepresentation cs (q⁻¹ * w * q) (xv χ a) = xv χ a) ∧
        ∃ q : W, ∀ w : W,
          F16.CoxeterSystem.geometricRepresentation cs w (xv χ (Rphi χ a)) = xv χ (Rphi χ a) ↔
            F16.CoxeterSystem.geometricRepresentation cs (q⁻¹ * w * q) (xv χ a) = xv χ a := by
  exact XwApi.xw cs hirr hrank χ

theorem p3 [Finite W] (cs : CoxeterSystem M W) (x y z : B) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : M x y ≠ 2) (h2 : M y z ≠ 2) (h3 : M x z = 2) : M x y = 3 ∨ M y z = 3 := by
  exact P3Api.p3 cs x y z hxy hyz hxz h1 h2 h3

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `h(W_J) = Q`'s Coxeter number; `ν` maps `α_{e i}` to
`α_{e (D i)}`. -/
theorem nj_even [Fintype B] [Finite W] (cs : CoxeterSystem M W) (Q : CoxFactor) (e : Q.B → B)
    (he : Function.Injective e) (hM : ∀ i i', Q.M i i' = M (e i) (e i')) (hrank : 2 ≤ Fintype.card Q.B)
    (heven : Even Q.chi.order) (ν : W) (D : Equiv.Perm Q.B)
    (hν : ∀ i, F16.CoxeterSystem.geometricRepresentation cs ν (simpleRoot (e i)) = simpleRoot (e (D i))) :
    ∀ i, Q.chi.colour (D i) = Q.chi.colour i := by
  exact NjApi.nj_even cs Q e he hM hrank heven ν D hν

open Classical in
/-- F lies in Dih(W') . a bijection `F` of `Φ_{≥-1}(W)` onto `Φ_{≥-1}(W')` mapping faces of `Γ` exactly onto faces of `Γ'` is
`g ∘ δ` with `δ` an isomorphism of the labelled Coxeter graphs acting on root labels and `g ∈ Dih(W') = ⟨S', R'⟩`
(`g = R'^k` or `S' R'^k`). none is a hypothesis here. -/
theorem iso_dih_diag
    (hC1 : ∀ (B' W' : Type) [Fintype B'] [Group W'] [Finite W'] (M' : CoxeterMatrix B')
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs'), CompatC1 χ')
    (hC5 : ∀ (B' W' : Type) [Fintype B'] [Group W'] [Finite W'] (M' : CoxeterMatrix B')
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs'), LinkNegC5 χ')
    {B₂ W₂ : Type} [Group W₂] {M₂ : CoxeterMatrix B₂} [Fintype B] [Finite W] [Fintype B₂] [Finite W₂]
    (cs : CoxeterSystem M W) (cs₂ : CoxeterSystem M₂ W₂) (hirr : IsIrreducible M) (hirr₂ : IsIrreducible M₂)
    (χ : Bicolouring cs) (χ₂ : Bicolouring cs₂) (F : (B →₀ ℝ) → (B₂ →₀ ℝ))
    (hF : Set.BijOn F (aPos cs : Set (B →₀ ℝ)) (aPos cs₂ : Set (B₂ →₀ ℝ)))
    (hface : ∀ f : Finset (B →₀ ℝ), f ⊆ aPos cs → (f ∈ gammaC χ ↔ f.image F ∈ gammaC χ₂)) :
    ∃ δ : B ≃ B₂, (∀ i j, M₂ (δ i) (δ j) = M i j) ∧ ∃ (k : ℕ) (s : Bool),
      ∀ a ∈ aPos cs, F a = (if s then Sphi χ₂ else id) ((Rphi χ₂)^[k] (Finsupp.mapDomain δ a)) := by
  exact IsoApi.iso_dih_diag hC1 hC5 cs cs₂ hirr hirr₂ χ χ₂ F hF hface

/-- "a
colour-preserving delta in Dih acts trivially on levels, so it lies in the kernel {1, iota}; a colour-reversing delta in
Dih acts as u -> 3 - u ...": for every finite irreducible `W`, a diagram automorphism `δ` (on root labels) that agrees on
`Φ_{≥-1}` with an element `R^k` or `S R^k` of `Dih` is the identity or `ι = -w₀` there.  No named hypothesis. -/
theorem dih_inter_diag [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (δ : Equiv.Perm B) (hδM : ∀ i i', M (δ i) (δ i') = M i i') (k : ℕ) (s : Bool)
    (hg : ∀ a ∈ aPos cs, (if s then Sphi χ else id) ((Rphi χ)^[k] a) = Finsupp.mapDomain δ a) :
    (∀ a ∈ aPos cs, Finsupp.mapDomain δ a = a) ∨
      ∀ a ∈ aPos cs, Finsupp.mapDomain δ a =
        -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a) := by
  exact DihApi.dih_inter_diag cs hirr χ δ hδM k s hg

end CORE2

end F51
