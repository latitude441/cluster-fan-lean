/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.Basic
public import Library.Base059.Orb
public import Library.Base059.Zero
public import Library.Base059.Flat
public import Library.Base059.Mono
public import Library.Base059.Shape
public import Library.Base059.Opp
public import Library.Base059.Mpc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- if h is odd, N_u = (h+1)/2 for u white and (h+3)/2 for
u black.  R^l(-alpha_u) is a positive root with x = c^{l-1} om_u for 1 <= l < N_u"; for every finite irreducible `W`, either colouring and every node `u`, `R^l(-α_u)` is a positive root with
`x = σ(c^{l-1}) ((1/2) ω_u)` for `1 ≤ l < N_u`. `N_u` is the first `l ≥ 1` with
`R^l(-α_u) ∈ -Π`. -/
theorem orb_a (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (u : Q.B) (l : ℕ) (hl1 : 1 ≤ l)
    (hlN : l < (if Q.chi.order % 2 = 0 then (Q.chi.order + 2) / 2
      else if Q.chi.colour u = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2)) :
    (F16.Rphi Q.chi)^[l] (-F16.simpleRoot u) ∈ F16.aPos Q.cs ∧
      F16.IsNonneg ((F16.Rphi Q.chi)^[l] (-F16.simpleRoot u)) ∧
      F16.xv Q.chi ((F16.Rphi Q.chi)^[l] (-F16.simpleRoot u)) =
        F16.CoxeterSystem.geometricRepresentation Q.cs ((Q.chi.prod true * Q.chi.prod false) ^ (l - 1))
          ((1 / 2 : ℝ) • ω u) := by
  exact F59.Orb.orb_a Q ω hω u l hl1 hlN

/-- for every finite irreducible `W` with odd `h` and either colouring, `R^{N_u}(-α_u) = -α_{θ_op u}`. -/
theorem orb_b_odd (Q : CoxFactor) (hodd : Q.chi.order % 2 = 1) (u : Q.B) :
    (F16.Rphi Q.chi)^[if Q.chi.colour u = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2]
        (-F16.simpleRoot u) = -F16.simpleRoot (F16.opp Q.cs Set.univ u) := by
  exact F59.Orb.orb_b_odd Q hodd u

theorem orb_c (Q : CoxFactor) :
    (∀ i, Q.chi.colour (F16.opp Q.cs Set.univ i) = Q.chi.colour i) ↔ Q.chi.order % 2 = 0 := by
  exact F59.Orb.orb_c Q

/-- for every finite irreducible `W`, either colouring, `F` and
colour-preserving diagram involution `θ`. -/
theorem zero (Q : CoxFactor) (F : Refl) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (hB : ∃ b' : Q.B →₀ ℝ, IsBLabel Q.cs Q.chi F θ b') :
    (∀ i, Q.chi.colour (F16.opp Q.cs Set.univ i) = Q.chi.colour i) ∧ Q.chi.order % 2 = 0 ∧
      ∀ a : Q.B →₀ ℝ, IsALabel Q.chi F θ a → ∀ t : Q.B, HasType Q.cs Q.chi ω a t →
        Q.chi.colour t = !F39.reflColour F ∧ θ t = t := by
  exact F59.Zero.zero Q F θ hθ hθ2 ω hω hB

/-- `W` finite, `θ` a diagram automorphism, `k = σ(h) θ`
fixing `σ(π) ω_t` and negating `z`: `z = ∑_J a_j σ(π') ω^P_j` with `π' ∈ π W_{S-t}`, `ν J = J`, `a ∘ ν = a` and
`k (σ(π') ω_j) = σ(π' w₀(S-t)) ω_{θ j}` on `J`. -/
theorem forced_flat [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω)
    (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i')
    (h π : W) (t : B) (z : B →₀ ℝ)
    (hy : F16.CoxeterSystem.geometricRepresentation cs h
        (Finsupp.mapDomain θ (F16.CoxeterSystem.geometricRepresentation cs π (ω t))) =
      F16.CoxeterSystem.geometricRepresentation cs π (ω t))
    (hz : F16.CoxeterSystem.geometricRepresentation cs h (Finsupp.mapDomain θ z) = -z) :
    ∃ π' : W, π⁻¹ * π' ∈ F16.parabolic cs ({t}ᶜ : Set B) ∧
      ∃ (J : Finset B) (a : B → ℝ), t ∉ J ∧ (∀ j ∈ J, 0 < a j) ∧
        z = ∑ j ∈ J, a j • F16.CoxeterSystem.geometricRepresentation cs π' (omP M ω t j) ∧
        (∀ j ∈ J, F16.opp cs ({t}ᶜ : Set B) (θ j) ∈ J ∧ a (F16.opp cs ({t}ᶜ : Set B) (θ j)) = a j) ∧
        ∀ j ∈ J, F16.CoxeterSystem.geometricRepresentation cs h
            (Finsupp.mapDomain θ (F16.CoxeterSystem.geometricRepresentation cs π' (ω j))) =
          F16.CoxeterSystem.geometricRepresentation cs (π' * F16.longest cs ({t}ᶜ : Set B)) (ω (θ j)) := by
  exact F59.Flat.forced_flat cs hω θ hθ h π t z hy hz

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- J') carries a cap frame and J' is a subset of J, then (t; J) does"; for every finite `W`, colouring, `F` and `θ`. -/
theorem capFrameIn_mono [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (θ : Equiv.Perm B) (ω : B → B →₀ ℝ) (t : B) (J' J : Finset B) (hJ : J' ⊆ J)
    (h : CapFrameIn cs χ F θ ω t J') : CapFrameIn cs χ F θ ω t J := by
  exact F59.Mono.capFrameIn_mono cs χ F θ ω t J' J hJ h

/-- "(ii) ... f_A + f_B = 2 and p_B = p_A + f_A - 1. y'', J_b)` its B-side
normal form: `σ(π)(c' ω_b) = z'`, `σ(π) y'' = ω_t`); `ν = ι_{S-t} θ`, `ν_B = ι_{S-b} θ θ_op`; `f_X` the `ν`-fixed and `2 p_X`
the `ν`-moved support nodes of side `X`.  For every finite irreducible `W`, colouring and colour-preserving diagram involution. -/
theorem shape (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω)
    (t : Q.B) (htθ : θ t = t) (J : Finset Q.B) (e : Q.B → ℝ) (z' : Q.B →₀ ℝ)
    (hJ : t ∉ J) (he : ∀ j ∈ J, 0 < e j) (hz : z' = ∑ j ∈ J, e j • omP Q.M ω t j) (hν : NuSym Q.cs θ t z')
    (b : Q.B) (Jb : Finset Q.B) (e' : Q.B → ℝ) (π : Q.G) (c' : ℝ) (hc' : 0 < c')
    (hb : F16.CoxeterSystem.geometricRepresentation Q.cs π (c' • ω b) = z') (hJb : b ∉ Jb) (he' : ∀ i ∈ Jb, 0 < e' i)
    (hy : F16.CoxeterSystem.geometricRepresentation Q.cs π (∑ i ∈ Jb, e' i • omP Q.M ω b i) = ω t) :
    (∃ pA pB : ℕ,
      (J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) ≠ j)).card = 2 * pA ∧
      (Jb.filter (fun i => F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) ≠ i)).card = 2 * pB ∧
      (J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) = j)).card +
          (Jb.filter (fun i => F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) = i)).card = 2 ∧
      pB + 1 = pA + (J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) = j)).card) ∧
    ((∃ j ∈ J, F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) ≠ j) ∨
      (∃ i ∈ Jb, F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) ≠ i) ∨
      (J.card = 1 ∧ Jb.card = 1)) := by
  exact F59.Shape.shape Q θ hθ hθ2 ω hω t htθ J e z' hJ he hz hν b Jb e' π c' hc' hb hJb he' hy

/-- a system (P, colouring, F, theta) -- P a finite
Coxeter group, possibly reducible, bicoloured, theta a colour-preserving diagram involution of P ... j a node with
nu j != j.  There is a cap label pair {c, d} of the row ... both labels of sign -1, and v in P with (x^P_c, x^P_d) =
v (om^P_j, om^P_{nu j})"; one positive factor `κ` for both vectors; -/
theorem opp_cap [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i') (hθc : ∀ i, χ.colour (θ i) = χ.colour i)
    (hθ2 : θ * θ = 1) (ω : B → B →₀ ℝ) (hω : IsFundWt M ω) (j : B) (hj : F16.opp cs Set.univ (θ j) ≠ j) :
    ∃ (c d : B →₀ ℝ) (v : W) (κ : ℝ), 0 < κ ∧ IsCapLabelPair χ F θ c d ∧ labSign χ F c = -1 ∧
      labSign χ F d = -1 ∧
      F16.CoxeterSystem.geometricRepresentation cs v (F16.xv χ c) = κ • ω j ∧
      F16.CoxeterSystem.geometricRepresentation cs v (F16.xv χ d) = κ • ω (F16.opp cs Set.univ (θ j)) := by
  exact F59.Opp.opp_cap cs χ F θ hθM hθc hθ2 ω hω j hj

/-- (W, colouring, F, theta); t a node with theta t = t and t in
kappa_A(F); j in S - t with nu j != j. the flat (t; {j, nu j}) carries a cap frame"; NO named hypothesis: for every finite irreducible `W`, either colouring, `F` and colour-preserving diagram
involution `θ`. -/
theorem m_pair_cap (Q : CoxFactor) (F : Refl) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (t : Q.B) (htθ : θ t = t)
    (htA : Q.chi.colour t = !F39.reflColour F) (j : Q.B) (hjt : j ≠ t)
    (hν : F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) ≠ j) :
    CapFrameIn Q.cs Q.chi F θ ω t {j, F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j)} := by
  exact F59.Mpc.m_pair_cap Q F θ hθ hθ2 ω hω t htθ htA j hjt hν

end CORE2

end F59
