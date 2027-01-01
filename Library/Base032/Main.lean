/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base032.Glue
public import Library.Base020.Main
public import Library.Base026.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F32

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- each `tauC χ e` maps `Φ_{≥-1}` into itself, and `Rphi χ` is a
bijection of `Φ_{≥-1}`.  Every finite `W`: -/
theorem tau_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact F20.tau_aPos cs (Glue.toF20 χ) (Glue.hsc20 cs)

/-- `q_2, …, q_{h+1}` are positive roots and `q_{h+2} = -α_{ι t}` (0-based walk:
`q_j = qWalk χ t (j - 1)`). -/
theorem path_P [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (t : B) :
    (∀ j, 2 ≤ j → j ≤ χ.order + 1 → qWalk χ t (j - 1) ∈ positiveRoots cs) ∧
      qWalk χ t (χ.order + 2 - 1) = -simpleRoot (opp cs Set.univ t) := by
  simp only [Glue.qWalk_eq]
  exact F20.path_P cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs) t

/-- if `ι t ≠ t`,
then `j ↦ q_j` is injective on `[1, h + 2]` and the `⟨τ_b, τ_w⟩`-orbit of `-α_t` is `{q_j : 1 ≤ j ≤ h + 2}`; if `ι t = t`,
then `h` is even, the orbit is `{q_j : 1 ≤ j ≤ L}` with `L = (h + 2) / 2`, `q_L` is a positive root, and `q_L` is fixed by
`τ^{(L)}` (`τ_{colour t}` for `L` odd, `τ_{-colour t}` for `L` even). -/
theorem path_O [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (t : B) :
    (opp cs Set.univ t ≠ t →
      Set.InjOn (fun j => qWalk χ t (j - 1)) (Set.Icc 1 (χ.order + 2)) ∧
        tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 (χ.order + 2)) ∧
      (opp cs Set.univ t = t →
        Even χ.order ∧
          tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 ((χ.order + 2) / 2) ∧
          qWalk χ t ((χ.order + 2) / 2 - 1) ∈ positiveRoots cs ∧
          tauC χ (if ((χ.order + 2) / 2) % 2 = 1 then χ.colour t else !χ.colour t)
              (qWalk χ t ((χ.order + 2) / 2 - 1)) = qWalk χ t ((χ.order + 2) / 2 - 1)) := by
  simp only [Glue.qWalk_eq]
  exact F20.path_O cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs) t

/-- "Every ⟨R⟩-orbit in `Φ_{≥-1}` has a nonempty intersection with `(-Π)`"; every almost positive root lies
on a walk `q_1(t), …, q_{h+2}(t)`, and every `R`-orbit meets `-Π`. -/
theorem path_E [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∃ t j, 1 ≤ j ∧ j ≤ χ.order + 2 ∧ qWalk χ t (j - 1) = a) ∧
      ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i := by
  simp only [Glue.qWalk_eq]
  exact F20.path_E cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)

/-- along the walk from `t`, for the `q_j` with `j ∈ [1, h + 2]` (`c = c_b c_w`; the library's `ω_t` is `(1/2) • ω t`):
white `t`: `x_{q_{2m+1}} = c^m c_w ω_t`, `x_{q_{2m+2}} = -c^{-m} c_w ω_t`; black `t`: `x_{q_{2m+1}} = -c^{-m} ω_t`,
`x_{q_{2m+2}} = c^m ω_t`. -/
theorem path_V [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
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
  simp only [Glue.qWalk_eq]
  exact F20.path_V cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs) ω hω t m

/-- `q_{h+3-j}(t) = q_j(ι t)` for `1 ≤ j ≤ h + 2`. -/
theorem twPath_b [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    ∀ t j, 1 ≤ j → j ≤ χ.order + 2 →
      qWalk χ t (χ.order + 3 - j - 1) = qWalk χ (opp cs Set.univ t) (j - 1) := by
  simp only [Glue.qWalk_eq]
  exact F20.twPath_b cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)

/-- for `σ = F θ` (`θ` colour-preserving, any order; `F ∈ {S, SR}`), the almost positive roots `a` with `σ a = a` are
exactly `A^θ_F ∪ B^θ_F` (`A^θ_F`: the sign `+1` labels, `B^θ_F`: the sign `-1` labels). -/
theorem twLabels [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i)
    (F : Refl) :
    ∀ a ∈ aPos cs, (Flab χ F (thetaV θ a) = a ↔ a ∈ Aset χ θ F ∪ Bset χ θ F) := by
  cases F
  · simp only [Glue.Bset_eq]
    exact F20.twLabels cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)
      θ hM hχ F20.Refl.S
  · simp only [Glue.Bset_eq]
    exact F20.twLabels cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)
      θ hM hχ F20.Refl.SR

/--  The binder `heven : colour t = κ(F)}`:
(i) `q_L` is injective on `κ`, `|Mid_F| = |κ|` and `Mid_F ⊆ Φ⁺`; (ii) `F q_L(t) = q_L(ι t)` for `t ∈ κ`; the factor `1/2`; (v) `m_F` is injective on `κ`. -/
theorem bch [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (heven : Even χ.order) (F : Refl) :
    Set.InjOn (qMid χ) {t | χ.colour t = kapF χ F} ∧
      (midF χ F).ncard = (Finset.univ.filter fun t => χ.colour t = kapF χ F).card ∧
      midF χ F ⊆ positiveRoots cs ∧
      (∀ t, χ.colour t = kapF χ F → Flab χ F (qMid χ t) = qMid χ (opp cs Set.univ t)) ∧
      (∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ s, χ.colour s = kapF χ F →
        xv χ (mF χ F s) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (ZF χ F) (ω s)) ∧
      (∀ a ∈ midF χ F, ∀ b ∈ midF χ F, a ≠ b → Compat χ a b) ∧
      Set.InjOn (mF χ F) {t | χ.colour t = kapF χ F} := by
  cases F
  · simp only [Glue.qMid_eq, Glue.midF_eq, Glue.mF_eq]
    exact F20.bch cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)
      heven F20.Refl.S
  · simp only [Glue.qMid_eq, Glue.midF_eq, Glue.mF_eq]
    exact F20.bch cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)
      heven F20.Refl.SR

/-- `heven : `B^θ_F = m_F '' J_B^θ(F)` with `J_B^θ(F) = {s ∈ κ(F) : θ s = ι s}`. -/
theorem bch_theta [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (heven : Even χ.order) (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j)
    (hχ : ∀ i, χ.colour (θ i) = χ.colour i) (F : Refl) :
    (∀ t, thetaV θ (qMid χ t) = qMid χ (θ t)) ∧
      Bset χ θ F = mF χ F '' {s | χ.colour s = kapF χ F ∧ θ s = opp cs Set.univ s} := by
  cases F
  · simp only [Glue.qMid_eq, Glue.mF_eq, Glue.Bset_eq]
    exact F20.bch_theta cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)
      heven θ hM hχ F20.Refl.S
  · simp only [Glue.qMid_eq, Glue.mF_eq, Glue.Bset_eq]
    exact F20.bch_theta cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)
      heven θ hM hχ F20.Refl.SR

/-- for every `D` with FZR-EX's properties, `Compat` is, on distinct almost positive roots,
symmetric, `R`-invariant, `τ_b`- and `τ_w`-invariant and equivalent to `D a b = 0`; it satisfies the negative-simple rule;
`-Π` is a cluster; and no root is compatible with itself. -/
theorem ifr22_all [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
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
  exact F20.ifr22 cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs) D hFZ

/--  Discharges:  Record as `ifr22_all`. -/
theorem ifr22_fzDC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b →
      (Compat χ a b ↔ Compat χ b a) ∧ (Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b) ∧
        (∀ e, Compat χ (tauC χ e a) (tauC χ e b) ↔ Compat χ a b) ∧ (Compat χ a b ↔ fzDC χ a b = 0)) ∧
      (∀ i, ∀ β ∈ positiveRoots cs, Compat χ (-simpleRoot i) β ↔ β i = 0) ∧
      (∀ i j, i ≠ j → Compat χ (-simpleRoot i) (-simpleRoot j)) ∧
      ∀ a, ¬ Compat χ a a := by
  exact F20.ifr22 cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)
    (F26.fzDC (Glue.toF26 χ)) (F26.hfz_fzDC cs (Glue.toF26 χ))

/--  Discharges: -/
theorem ifr22 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    ∃ D : (B →₀ ℝ) → (B →₀ ℝ) → ℝ,
      ((∀ i, ∀ β ∈ aPos cs, D (-simpleRoot i) β = max (β i) 0) ∧
        (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, D a b = D b a) ∧
        (∀ e, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, D (tauC χ e a) (tauC χ e b) = D a b)) ∧
      ((∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b →
        (Compat χ a b ↔ Compat χ b a) ∧ (Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b) ∧
          (∀ e, Compat χ (tauC χ e a) (tauC χ e b) ↔ Compat χ a b) ∧ (Compat χ a b ↔ D a b = 0)) ∧
        (∀ i, ∀ β ∈ positiveRoots cs, Compat χ (-simpleRoot i) β ↔ β i = 0) ∧
        (∀ i j, i ≠ j → Compat χ (-simpleRoot i) (-simpleRoot j)) ∧
        ∀ a, ¬ Compat χ a a) := by
  exact ⟨fzDC χ, F26.hfz_fzDC cs (Glue.toF26 χ),
    F20.ifr22 cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)
      (F26.fzDC (Glue.toF26 χ)) (F26.hfz_fzDC cs (Glue.toF26 χ))⟩

end CORE

end F32
