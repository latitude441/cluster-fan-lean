/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.PrintFan

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Propositions 5.7 to 5.10 of the first fan paper, for `CPF(W)`

Source: "Cluster parking functions and the doubled cluster fan", Section 5. The proofs are in the files `PrintPair` and `PrintFan`; this file states them together.
-/

namespace PRINTFIVE

open F1 F16 F74 FUSSP1 FUSSFAN
open FANCHAR (IsWindow)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-- **Propositions 5.7 (for the window that starts at the time 0), 5.8, 5.9 and 5.10 of the print, for `m = 1`.**

Statement. Let `C`, `D` be clusters, given by the lists `x`, `y` of their labels: places `(t, d_x)` with `0 ≤ t ≤ h + 1`. Let `L = h + 2`.
(5.7) There is exactly one matrix `(G_ab)`, and there is an element `r` of `W`, the transition element `r_0(C, D)`, such that for all `u ∈ W`: each vertex `[a; l_a]` of
`[C, 1]` is linked with each vertex `[b; u l_b]` of `[D, u]` if and only if `u = r`.
Let now `u` be such that all these pairs are linked, and let `u l_b = Σ_a P_ab l_a`.
(5.8) The determinant of `(P_ab sin(π (t_b + 1 - t_a) / L))` is not `0` and its sign is `o(C) o(D)`, where `o` is the sign of the determinant of the roots. This matrix is
`(sin(π E_ab / L) G_ab)` of the print: it is the matrix of the imaginary parts of the rays of the second copy, after the turn that makes the ray of `a` real.
(5.9) For each `b₀ ∈ D` there are a list `y'` that agrees with `y` except at `b₀` and `u' ∈ W` such that all pairs for `y'`, `u'` are linked and the vectors at the other labels are
the same; and if two such pairs are both different from the given one, they are equal. The determinant of (5.8) for `y'`, `u'` has the other sign.
(5.10) If `Σ_a p_a ζ^(t_a) l_a + Σ_b q_b ζ^(t_b + 1) u l_b` with `p, q ≥ 0` has the imaginary part `0`, each term has the imaginary part `0`.

Hand proof. (5.7) The products `⟨l_a, u l_b⟩` of a linked pair are those of the lifts in one window; the `l_a` are a basis, so they fix `u l_b`, and the `l_b` are a basis, so they
fix `u`. The element `r` with `r l_b = Σ_a ± G_ab l_a` has these products, because the `γ^k l_a` in one window have the Gram matrix of the `l_a`. For `m = 1` two places with the
time difference `h + 1` have the product `0`, so the condition for all `m` (Lemma 5.6) holds without an assumption, and all pairs are linked.
(5.8) is Theorem A at `θ = π / (h + 2)` with `sgn det G = o(C) o(D)`. (5.9) By Section 2.3 there is exactly one other cluster that contains `D ∖ {b₀}`; the element is that of (5.7)
for this cluster; the vectors at the other labels are fixed by their products; `o` changes its sign at a flip. (5.10) The sum over a window that ends before a good time is `0`, by a
comparison of the lengths; the difference of the sums at two good times is a combination, with one sign, of positive roots of one frame, so all its terms are `0`.

Fidelity. The printed Proposition 5.7 is for each window start `s`; here `s = 0`, the case that Section 5 uses; the file `PrintTrn` has every `s`. "Linked" is the relation `FUSSP1.Lkd` for `m = 1`; its agreement
with the adjacency of Definition 1.1 is `FANLINK.unitProof_FANLINK` and `FUSSLEVONE.xi_one`. The printed Proposition 5.8 is for the determinant of the `2n` rays; its proof reduces
it to the determinant that is stated here. Proposition 5.9 is stated for a vertex of the second copy; the walls of the first copy are in `PRINTFAN.wall`, where they are moved to
this case by `ζ`, while the print uses Lemma 4.8 (3) for them. Proposition 5.10 is stated here for `m = 1`. -/
def UNIT_PRINTFIVE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ x y : B → ℤ × (B →₀ ℝ), Lst cs χ 1 x → Lst cs χ 1 y →
    -- Proposition 5.7
    ((∃! G : Matrix B B ℝ, IsWindow χ (fun i => (x i).2) (fun j => (y j).2) G) ∧
      ∃ r : W, ∀ u : W, (∀ i j, Lkd cs χ 1 (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j)))) ↔ u = r) ∧
    ∀ u : W, (∀ i j, Lkd cs χ 1 (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j)))) →
    -- Proposition 5.8
    (∀ P : Matrix B B ℝ, (∀ j, cs.geometricRepresentation u (lw χ (y j)) = ∑ i, P i j • lw χ (x i)) →
      (Matrix.of fun i j => P i j * Real.sin (Real.pi * (((y j).1 : ℝ) + 1 - ((x i).1 : ℝ)) / ((χ.order : ℝ) + 2))).det ≠ 0 ∧
      SignType.sign (Matrix.of fun i j => P i j * Real.sin (Real.pi * (((y j).1 : ℝ) + 1 - ((x i).1 : ℝ)) / ((χ.order : ℝ) + 2))).det =
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det fun i => (x i).2) *
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det fun j => (y j).2)) ∧
    -- Proposition 5.9
    (∀ b₀ : B, (∃ (y' : B → ℤ × (B →₀ ℝ)) (u' : W), Lst cs χ 1 y' ∧ (∀ i, i ≠ b₀ → y' i = y i) ∧ y' b₀ ≠ y b₀ ∧
        (∀ i, i ≠ b₀ → cs.geometricRepresentation u' (lw χ (y' i)) = cs.geometricRepresentation u (lw χ (y i))) ∧
        (∀ i j, Lkd cs χ 1 (x i, lw χ (x i)) (y' j, cs.geometricRepresentation u' (lw χ (y' j)))) ∧
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det fun j => (y' j).2) =
          -SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det fun j => (y j).2)) ∧
      ∀ (y₁ y₂ : B → ℤ × (B →₀ ℝ)) (u₁ u₂ : W), Lst cs χ 1 y₁ → Lst cs χ 1 y₂ → (∀ i, i ≠ b₀ → y₁ i = y i) → (∀ i, i ≠ b₀ → y₂ i = y i) → y₁ b₀ ≠ y b₀ → y₂ b₀ ≠ y b₀ →
        (∀ i j, Lkd cs χ 1 (x i, lw χ (x i)) (y₁ j, cs.geometricRepresentation u₁ (lw χ (y₁ j)))) →
        (∀ i j, Lkd cs χ 1 (x i, lw χ (x i)) (y₂ j, cs.geometricRepresentation u₂ (lw χ (y₂ j)))) → y₁ = y₂ ∧ u₁ = u₂) ∧
    -- Proposition 5.10
    ∀ p q : B → ℝ, (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
      (∑ i, (p i * Real.sin (((x i).1 : ℝ) * Real.pi / ((χ.order : ℝ) + 2))) • lw χ (x i)) +
        (∑ j, (q j * Real.sin ((((y j).1 : ℝ) + 1) * Real.pi / ((χ.order : ℝ) + 2))) • cs.geometricRepresentation u (lw χ (y j))) = 0 →
      (∀ i, p i * Real.sin (((x i).1 : ℝ) * Real.pi / ((χ.order : ℝ) + 2)) = 0) ∧
      ∀ j, q j * Real.sin ((((y j).1 : ℝ) + 1) * Real.pi / ((χ.order : ℝ) + 2)) = 0

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
  {x y : B → ℤ × (B →₀ ℝ)} (hx : Lst cs χ 1 x) (hy : Lst cs χ 1 y)

include hM hx hy in
/-- **Proposition 5.7** at `s = 0` -/
theorem p57 : ∃ r : W, ∀ u : W, (∀ i j, Lkd cs χ 1 (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j)))) ↔ u = r := by
  have ha' := PRINTPAIR.lst_lists cs χ hM rfl hy
  obtain ⟨G, hG, -⟩ := ((PRINTPHASE.unitProof_PRINTPHASE B W M cs hM χ).2.1 _ _ (PRINTPAIR.lst_lists cs χ hM rfl hx) ha').1
  obtain ⟨r, hr⟩ := PRINTPAIR.trans1 cs χ hM rfl hx hy hG
  have hs : ∀ j, PRINTPAIR.Star cs χ hM x (y j) (cs.geometricRepresentation r (lw χ (y j))) := fun j => by rw [hr]; exact PRINTPAIR.star_G cs χ hM rfl hx hy hG j
  refine ⟨r, fun u => ⟨fun hl => ?_, ?_⟩⟩
  · exact FANTRANS.basis_unique cs χ hM ha' fun j => PRINTPAIR.star_uniq cs χ hM hx (PRINTPAIR.star_lkd cs χ hM rfl hx hy hl j) (hs j)
  · rintro rfl i j
    obtain ⟨vt, hV⟩ := mdl_ex cs hM χ (m := 1) le_rfl
    exact lkd_of cs χ hM hV le_rfl (hx.lbl i).1 (hy.lbl j).1 (of_lkW cs χ hM hV (hx.lbl i).1 (hy.lbl j).1 (PRINTPAIR.lkw_of cs χ hM rfl hx hy hs i j))

end

theorem unitProof_PRINTFIVE : UNIT_PRINTFIVE := by
  intro B W _ _ M _ _ cs hM χ x y hx hy
  have hN : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  have hf : ∀ (y : B → ℤ × (B →₀ ℝ)) (P : Matrix B B ℝ), fsM χ 1 x y P = Matrix.of fun i j => P i j * Real.sin (Real.pi * (((y j).1 : ℝ) + 1 - ((x i).1 : ℝ)) / ((χ.order : ℝ) + 2)) := fun y P => by
    ext i j
    unfold fsM
    rw [Matrix.of_apply, Matrix.of_apply, hN]
    congr 2
    ring
  refine ⟨⟨((PRINTPHASE.unitProof_PRINTPHASE B W M cs hM χ).2.1 _ _ (PRINTPAIR.lst_lists cs χ hM rfl hx) (PRINTPAIR.lst_lists cs χ hM rfl hy)).1, p57 cs χ hM hx hy⟩, fun u hl => ⟨fun P hP => ?_, fun b₀ => ⟨?_, ?_⟩, ?_⟩⟩
  · rw [← hf]; exact PRINTPAIR.det1 cs χ hM rfl hx hy hl hP
  · obtain ⟨y', u', hy', h1, h2, h3, h4⟩ := PRINTPAIR.sec1 cs χ hM rfl hx hy hl b₀
    obtain ⟨vt, hV⟩ := mdl_ex cs hM χ (m := 1) le_rfl
    have hl' : ∀ i j, Lkd cs χ 1 (x i, lw χ (x i)) (y' j, cs.geometricRepresentation u' (lw χ (y' j))) := fun i j =>
      lkd_of cs χ hM hV le_rfl (hx.lbl i).1 (hy'.lbl j).1 (of_lkW cs χ hM hV (hx.lbl i).1 (hy'.lbl j).1 (h4 i j))
    refine ⟨y', u', hy', h1, h2, h3, hl', ?_⟩
    obtain ⟨b, hb⟩ := bas cs χ hM hx
    have hP : ∀ (y : B → ℤ × (B →₀ ℝ)) (u : W) j, cs.geometricRepresentation u (lw χ (y j)) = ∑ i, (Matrix.of fun i j => b.repr (cs.geometricRepresentation u (lw χ (y j))) i : Matrix B B ℝ) i j • lw χ (x i) := fun y u j => by
      conv_lhs => rw [← b.sum_repr (cs.geometricRepresentation u (lw χ (y j)))]
      exact Finset.sum_congr rfl fun i _ => by rw [hb]; rfl
    obtain ⟨n1, s1⟩ := PRINTPAIR.det1 cs χ hM rfl hx hy hl (hP y u)
    obtain ⟨n2, s2⟩ := PRINTPAIR.det1 cs χ hM rfl hx hy' hl' (hP y' u')
    have h5 := PRINTPAIR.flip1 cs χ hM rfl hx hy hl hy' hl' b₀ h1 h2 (hP y u) (hP y' u')
    rw [← sign_eq_neg_one_iff, sign_mul, s1, s2] at h5
    change PRINTPAIR.orl y' = -PRINTPAIR.orl y
    have key : ∀ a b c : SignType, a * b * (a * c) = -1 → c = -b := by decide
    exact key _ _ _ h5
  · intro y₁ y₂ u₁ u₂ hy₁ hy₂ e₁ e₂ n₁ n₂ l₁ l₂
    have hz : y₁ = y₂ := by
      rcases PRINTPAIR.wall1 cs χ hM rfl hx hy hl b₀ y₁ y₂ u₁ u₂ hy₁ hy₂ e₁ e₂ l₁ l₂ with h | h | h
      · exact absurd h.1 n₁
      · exact absurd h.1 n₂
      · funext i
        by_cases hi : i = b₀
        · rw [hi]; exact h.1.symm
        · rw [e₁ i hi, e₂ i hi]
    subst hz
    obtain ⟨r, hr⟩ := p57 cs χ hM hx hy₁
    exact ⟨rfl, ((hr u₁).1 l₁).trans ((hr u₂).1 l₂).symm⟩
  · intro p q hp hq h0
    have h := PRINTFAN.pt1 B W M cs hM χ 1 rfl x y hx hy u hl p q hp hq
    simp only [hN, one_mul] at h
    exact h h0

end PRINTFIVE
