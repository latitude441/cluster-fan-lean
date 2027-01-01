/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base020.Basic
public import Library.Base020.Glue
public import Library.Base020.TauApi
public import Library.Base020.L0Api
public import Library.Base020.PathApi
public import Library.Base020.OrbApi
public import Library.Base020.VecApi
public import Library.Base020.LabApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F20

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- no hypothesis):
`Sphi χ = tauC χ true` and `Rphi χ = tauC χ true ∘ tauC χ false` on ALL of `V`; `Sphi χ ∘ Rphi χ = tauC χ false`
on `Φ_{≥-1}` (it fails off `Φ_{≥-1}`: each `tauC χ e` is an involution on `Φ_{≥-1}`. -/
theorem tau_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a, Sphi χ a = tauC χ true a) ∧
      (∀ a, Rphi χ a = tauC χ true (tauC χ false a)) ∧
      (∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = tauC χ false a) ∧
      ∀ e, ∀ a ∈ aPos cs, tauC χ e (tauC χ e a) = a := by
  exact TauApi.tau_eq cs χ

/-- relative to (HSC): each `tauC χ e` maps `Φ_{≥-1}` into itself, and `Rphi χ` is a bijection of
`Φ_{≥-1}`. -/
theorem tau_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact TauApi.tau_aPos cs χ hSC

/-- `θ` commutes with `c_b`, `c_w` and `c`; `θ s_i θ⁻¹ = s_{θ i}`; and
`θ x_a = x_{θ a}`. -/
theorem lemma0_comm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) :
    (∀ e v, thetaV θ (CoxeterSystem.geometricRepresentation cs (χ.prod e) v) =
        CoxeterSystem.geometricRepresentation cs (χ.prod e) (thetaV θ v)) ∧
      (∀ v, thetaV θ (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v) =
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (thetaV θ v)) ∧
      (∀ i v, thetaV θ (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) =
        CoxeterSystem.geometricRepresentation cs (cs.simple (θ i)) (thetaV θ v)) ∧
      ∀ a, thetaV θ (xv χ a) = xv χ (thetaV θ a) := by
  exact L0Api.lemma0_comm cs χ θ hM hχ

/-- (iii), `s_F(θ a) = s_F(a)`, and `θ` commutes with `S`, `R`, `τ_b`
and `τ_w` on all of `V`. -/
theorem lemma0_stable [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) :
    thetaV θ '' (aPos cs : Set (B →₀ ℝ)) = (aPos cs : Set (B →₀ ℝ)) ∧
      thetaV θ '' positiveRoots cs = positiveRoots cs ∧
      (∀ e, thetaV θ '' {a | ∃ i, χ.colour i = e ∧ a = -simpleRoot i} =
        {a | ∃ i, χ.colour i = e ∧ a = -simpleRoot i}) ∧
      ∀ a, thetaV θ (Sphi χ a) = Sphi χ (thetaV θ a) ∧ thetaV θ (Rphi χ a) = Rphi χ (thetaV θ a) ∧
        ∀ e, thetaV θ (tauC χ e a) = tauC χ e (thetaV θ a) := by
  exact L0Api.lemma0_stable cs χ θ hM hχ

open Classical in
/-- `θ` normalises `σ(W)` (`θ σ(z) θ⁻¹ = σ(z')`,
`z'` the library's `θ(z)`); and `D_θ` maps the faces of `CPF` onto the faces of `CPF` (a simplicial
automorphism). -/
theorem lemma0_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) :
    (∀ a b, Compat χ (thetaV θ a) (thetaV θ b) ↔ Compat χ a b) ∧
      (∀ f, f ∈ gammaC χ ↔ f.image (thetaV θ) ∈ gammaC χ) ∧
      (∀ z : W, ∃ z' : W, ∀ v, thetaV θ (CoxeterSystem.geometricRepresentation cs z v) =
        CoxeterSystem.geometricRepresentation cs z' (thetaV θ v)) ∧
      ∀ f, f ∈ cpf cs χ ↔ f.image (Dtheta θ) ∈ cpf cs χ := by
  exact L0Api.lemma0_cpf cs χ θ hM hχ

/-- `θ w₀ θ⁻¹ = w₀` (on `V`), and `θ` commutes with `ι`. Only `hM` is needed
(tested for every diagram automorphism, colour-preserving or not). -/
theorem lemma0_w0 [Finite W] (cs : CoxeterSystem M W) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) :
    (∀ v, thetaV θ (CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v) =
        CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (thetaV θ v)) ∧
      ∀ i, opp cs Set.univ (θ i) = θ (opp cs Set.univ i) := by
  exact L0Api.lemma0_w0 cs θ hM

/-- `q_2, …, q_{h+1}` are positive roots
and `q_{h+2} = -α_{ι t}`. -/
theorem path_P [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (∀ j, 2 ≤ j → j ≤ χ.order + 1 → qWalk χ t (j - 1) ∈ positiveRoots cs) ∧
      qWalk χ t (χ.order + 2 - 1) = -simpleRoot (opp cs Set.univ t) := by
  exact PathApi.path_P cs hirr χ hRED hSC t

/-- if `ι t ≠ t`, then `j ↦ q_j` is
injective on `[1, h + 2]` and the `⟨τ_b, τ_w⟩`-orbit of `-α_t` is `{q_j : 1 ≤ j ≤ h + 2}`; if `ι t = t`, then `h`
is even, the orbit is `{q_j : 1 ≤ j ≤ L}` with `L = (h + 2) / 2`, `q_L` is a positive root, and `q_L` is fixed by
`τ^{(L)}` (`τ_{colour t}` for `L` odd, `τ_{-colour t}` for `L` even). -/
theorem path_O [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (opp cs Set.univ t ≠ t →
      Set.InjOn (fun j => qWalk χ t (j - 1)) (Set.Icc 1 (χ.order + 2)) ∧
        tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 (χ.order + 2)) ∧
      (opp cs Set.univ t = t →
        Even χ.order ∧
          tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 ((χ.order + 2) / 2) ∧
          qWalk χ t ((χ.order + 2) / 2 - 1) ∈ positiveRoots cs ∧
          tauC χ (if ((χ.order + 2) / 2) % 2 = 1 then χ.colour t else !χ.colour t)
              (qWalk χ t ((χ.order + 2) / 2 - 1)) = qWalk χ t ((χ.order + 2) / 2 - 1)) := by
  exact OrbApi.path_O cs hirr χ hRED hSC t

/-- "Every ⟨R⟩-orbit in `Φ_{≥-1}` has a
nonempty intersection with `(-Π)`"; every almost positive root lies on a
walk `q_1(t), …, q_{h+2}(t)`, and every `R`-orbit meets `-Π`. -/
theorem path_E [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    (∀ a ∈ aPos cs, ∃ t j, 1 ≤ j ∧ j ≤ χ.order + 2 ∧ qWalk χ t (j - 1) = a) ∧
      ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i := by
  exact ⟨PathApi.walk_cover cs hirr χ hRED hSC, OrbApi.Rphi_orbit cs hirr χ hRED hSC⟩

/-- along the walk from `t`, for the
`q_j` with `j ∈ [1, h + 2]` (`c = c_b c_w`;
white `t`: `x_{q_{2m+1}} = c^m c_w ω_t`, `x_{q_{2m+2}} = -c^{-m} c_w ω_t`;
black `t`: `x_{q_{2m+1}} = -c^{-m} ω_t`, `x_{q_{2m+2}} = c^m ω_t`. -/
theorem path_V [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (m : ℕ) :
    (χ.colour t = false →
      (2 * m + 1 ≤ χ.order + 2 → xv χ (qWalk χ t (2 * m + 1 - 1)) =
        (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m * χ.prod false) (ω t)) ∧
      (2 * m + 2 ≤ χ.order + 2 → xv χ (qWalk χ t (2 * m + 2 - 1)) =
        -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          (((χ.prod true * χ.prod false) ^ m)⁻¹ * χ.prod false) (ω t)))) ∧
      (χ.colour t = true →
        (2 * m + 1 ≤ χ.order + 2 → xv χ (qWalk χ t (2 * m + 1 - 1)) =
          -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
            ((χ.prod true * χ.prod false) ^ m)⁻¹ (ω t))) ∧
        (2 * m + 2 ≤ χ.order + 2 → xv χ (qWalk χ t (2 * m + 2 - 1)) =
          (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
            ((χ.prod true * χ.prod false) ^ m) (ω t))) := by
  exact VecApi.path_V cs hirr χ hRED hSC ω hω t m

/-- `h` even
⇒ `w₀ = c^{h/2}`; `h` is even iff `ι` keeps the colours; `h` odd ⇒ `ι` fixes no node and exchanges the colours. -/
theorem path_COR [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order → longest cs Set.univ = (χ.prod true * χ.prod false) ^ (χ.order / 2)) ∧
      (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) := by
  exact PathApi.path_COR cs hirr χ

/-- no hypothesis beyond `θ`'s: `θ q_j(t) = q_j(θ t)` for every
`t` and every index (`k = j - 1`). -/
theorem twPath_a [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) :
    ∀ t k, thetaV θ (qWalk χ t k) = qWalk χ (θ t) k := by
  exact L0Api.twPath_a cs χ θ hM hχ

/-- walk reversal,
`q_{h+3-j}(t) = q_j(ι t)` for `1 ≤ j ≤ h + 2`. -/
theorem twPath_b [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    ∀ t j, 1 ≤ j → j ≤ χ.order + 2 →
      qWalk χ t (χ.order + 3 - j - 1) = qWalk χ (opp cs Set.univ t) (j - 1) := by
  exact PathApi.twPath_b cs hirr χ hRED hSC

/-- for `σ = F θ` (`θ` colour-preserving,
any order; `F ∈ {S, SR}`), the almost positive roots `a` with `σ a = a` are exactly `A^θ_F ∪ B^θ_F` (`A^θ_F`: the
sign `+1` labels, `B^θ_F`: the sign `-1` labels). -/
theorem twLabels [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i)
    (F : Refl) :
    ∀ a ∈ aPos cs, (Flab χ F (thetaV θ a) = a ↔ a ∈ Aset χ θ F ∪ Bset χ θ F) := by
  exact LabApi.twLabels cs hirr χ hRED hSC θ hM hχ F

/-- `h` even), with `κ = {t : colour t = κ(F)}`: (i) `q_L` is injective on `κ`, `|Mid_F| = |κ|` and
`Mid_F ⊆ Φ⁺`; (ii) `F q_L(t) = q_L(ι t)` for `t ∈ κ`;
the factor `1/2`; (v) `m_F` is
injective on `κ`. -/
theorem bch [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (heven : Even χ.order) (F : Refl) :
    Set.InjOn (qMid χ) {t | χ.colour t = kapF χ F} ∧
      (midF χ F).ncard = (Finset.univ.filter fun t => χ.colour t = kapF χ F).card ∧
      midF χ F ⊆ positiveRoots cs ∧
      (∀ t, χ.colour t = kapF χ F → Flab χ F (qMid χ t) = qMid χ (opp cs Set.univ t)) ∧
      (∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ s, χ.colour s = kapF χ F →
        xv χ (mF χ F s) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (ZF χ F) (ω s)) ∧
      (∀ a ∈ midF χ F, ∀ b ∈ midF χ F, a ≠ b → Compat χ a b) ∧
      Set.InjOn (mF χ F) {t | χ.colour t = kapF χ F} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := LabApi.bch_comb cs hirr χ hRED hSC heven F
  exact ⟨h1, h2, h3, h4, VecApi.bch_xv cs hirr χ hRED hSC heven F, h5, h6⟩

/-- `h` even): `B^θ_F = m_F '' J_B^θ(F)` with
`J_B^θ(F) = {s ∈ κ(F) : θ s = ι s}`. -/
theorem bch_theta [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (heven : Even χ.order) (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j)
    (hχ : ∀ i, χ.colour (θ i) = χ.colour i) (F : Refl) :
    (∀ t, thetaV θ (qMid χ t) = qMid χ (θ t)) ∧
      Bset χ θ F = mF χ F '' {s | χ.colour s = kapF χ F ∧ θ s = opp cs Set.univ s} := by
  exact LabApi.bch_theta cs hirr χ hRED hSC heven θ hM hχ F

/-- it satisfies the negative-simple rule; `-Π` is a
cluster; and no root is compatible with itself. -/
theorem ifr22 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (D : (B →₀ ℝ) → (B →₀ ℝ) → ℝ)
    (hFZ : (∀ i, ∀ β ∈ aPos cs, D (-simpleRoot i) β = max (β i) 0) ∧
      (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, D a b = D b a) ∧
      (∀ e, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, D (tauC χ e a) (tauC χ e b) = D a b)) :
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b →
      (Compat χ a b ↔ Compat χ b a) ∧ (Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b) ∧
        (∀ e, Compat χ (tauC χ e a) (tauC χ e b) ↔ Compat χ a b) ∧ (Compat χ a b ↔ D a b = 0)) ∧
      (∀ i, ∀ β ∈ positiveRoots cs, Compat χ (-simpleRoot i) β ↔ β i = 0) ∧
      (∀ i j, i ≠ j → Compat χ (-simpleRoot i) (-simpleRoot j)) ∧
      ∀ a, ¬ Compat χ a a := by
  exact TauApi.ifr22_of cs χ hSC (OrbApi.Rphi_orbit cs hirr χ hRED hSC) D hFZ

end CORE

end F20
