/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanelem
public import ShortFan.Family
public import ShortFan.ExampleA3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Formula (8.1) and Example 4.6 for the printed operator on the printed quotient of the cut spaces

The definitions `IsPrj`, `IsMo` and the theorem `mo_iff` are copied word for word from `Library/Steps/Fcjoine.lean` of the release. That file needs the modules `P6h34t` and `Rem3`, which compile for 23 minutes each; the
copied part needs only `Fanelem` and `Fanchar`.
-/

set_option linter.all false

namespace SHORTFAN
open F1 F16 F74 FANCHAR FANELEM Polynomial
open HXT41 (levIdx)
open MOPOLY (Labels sl)
open FANPERRON (Gam)

section DefsMo
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `u` is the projection of `w` to the cut space at `s`, along the span of the lifts of `D` before `s` and the lifts of `C` from `s` on. -/
def IsPrj (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (s : ℤ) (w u : HH B) : Prop :=
  u ∈ cut χ a a' G s ∧ w - u ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)

/-- `Mo = Up + Dn` on the quotient `V` of the sum of all cut spaces by the image of `sh - 1`: the class of `w` at `s` goes to the class of the projection of `w` at `s + 1` plus
the class of the projection of `w` at `s - 1`. -/
def IsMo (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (T : Module.End ℝ (CutSum χ a a' G)) (X : Module.End ℝ (Quo χ a a' G T)) : Prop :=
  ∀ (s : ℤ) (w : cut χ a a' G s) (u : cut χ a a' G (s + 1)) (v : cut χ a a' G (s - 1)), IsPrj χ a a' G (s + 1) w u → IsPrj χ a a' G (s - 1) w v →
    X (cl χ a a' G T s w) = cl χ a a' G T (s + 1) u + cl χ a a' G T (s - 1) v
end DefsMo

/-- (copied from `FCJOINE.mo_iff`) the isomorphism of the printed quotient with the space of the periodic sequences carries the printed operator to `U + D` -/
theorem mo_iff {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {T : Module.End ℝ (CutSum χ a a' G)} (hT : IsShift χ a a' G T) :
    ∃ (e : Quo χ a a' G T ≃ₗ[ℝ] cutSeq χ a a' G) (U D : Module.End ℝ (cutSeq χ a a' G)), IsUp χ a a' G U ∧ IsDn χ a a' G D ∧
      ∀ X : Module.End ℝ (Quo χ a a' G T), IsMo χ a a' G T X ↔ X = e.symm.conj (U + D) := by
  obtain ⟨-, ⟨hfin, ⟨U, hU, -⟩, ⟨D, hD, -⟩⟩, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').2 G hG
  obtain ⟨-, -, hQ⟩ := FANELEM.unitProof_FANELEM.2.2.2.1 B W M cs hM χ a a' ha ha' G hG
  obtain ⟨-, e, he, heU, heD⟩ := hQ T hT
  refine ⟨e, U, D, hU, hD, ?_⟩
  have pU : ∀ (s : ℤ) (w : cut χ a a' G s), ∃ u : cut χ a a' G (s + 1), IsPrj χ a a' G (s + 1) w u := fun s w => by
    refine ⟨⟨(U (e (cl χ a a' G T s w))).1 (s + 1), (U (e (cl χ a a' G T s w))).2.1 _⟩, (U (e (cl χ a a' G T s w))).2.1 _, ?_⟩
    have := hU (e (cl χ a a' G T s w)) (s + 1)
    rwa [show s + 1 - 1 = s by ring, (he s w).1] at this
  have pD : ∀ (s : ℤ) (w : cut χ a a' G s), ∃ u : cut χ a a' G (s - 1), IsPrj χ a a' G (s - 1) w u := fun s w => by
    refine ⟨⟨(D (e (cl χ a a' G T s w))).1 (s - 1), (D (e (cl χ a a' G T s w))).2.1 _⟩, (D (e (cl χ a a' G T s w))).2.1 _, ?_⟩
    have := hD (e (cl χ a a' G T s w)) (s - 1)
    rwa [show s - 1 + 1 = s by ring, (he s w).1] at this
  have h0 : IsMo χ a a' G T (e.symm.conj (U + D)) := fun s w u v hu hv => by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearMap.add_apply, heU U hU s w u hu.2, heD D hD s w v hv.2, ← map_add, LinearEquiv.symm_apply_apply]
  refine fun X => ⟨fun hX => ?_, fun h => h ▸ h0⟩
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext ℝ fun s => LinearMap.ext fun w => ?_)
  obtain ⟨u, hu⟩ := pU s w
  obtain ⟨v, hv⟩ := pD s w
  exact (hX s w u v hu hv).trans (h0 s w u v hu hv).symm

/-- **The printed operator has the polynomial of the operator on the periodic sequences.**

SOURCE: the short paper on the doubled cluster fan, Section 4 (the operator `Mo = Up + Dn` on the sum of the cut spaces modulo the shift), for formula (8.1) and Example 4.6.

HAND PROOF. Send the class of a vector `w` of the cut space at `s` to the periodic sequence with the entry `w` at `s` and `0` at the other times modulo `h + 2`. This is an isomorphism of the printed quotient onto the space of the periodic
sequences. It carries `Up` to `U` and `Dn` to `D` on each class, so the printed operator exists, is unique and is conjugate to `U + D`. Conjugate operators have the same characteristic polynomial.

FIDELITY. `Quo χ a a' G T` is the printed quotient of the direct sum of the cut spaces by the image of `sh - 1`, `T` is the shift, and `IsMo` is the printed rule for `Mo = Up + Dn`, word for word the definition `FCJOINE.IsMo` of the
release (`ClusterFan.Proposition_4_3_a`). -/
theorem charpoly_mo {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {P : ℝ[X]}
    (hP : ∃ _ : Module.Finite ℝ (cutSeq χ a a' G), ∀ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D → (U + D).charpoly = P) :
    (∃! T : Module.End ℝ (CutSum χ a a' G), IsShift χ a a' G T) ∧ ∀ T : Module.End ℝ (CutSum χ a a' G), IsShift χ a a' G T →
      ∃ _ : Module.Finite ℝ (Quo χ a a' G T), (∃! X : Module.End ℝ (Quo χ a a' G T), IsMo χ a a' G T X) ∧ ∀ X : Module.End ℝ (Quo χ a a' G T), IsMo χ a a' G T X → X.charpoly = P := by
  refine ⟨(FANELEM.unitProof_FANELEM.2.2.2.1 B W M cs hM χ a a' ha ha' G hG).2.1, fun T hT => ?_⟩
  obtain ⟨hf0, hP⟩ := hP
  obtain ⟨e, U, D, hU, hD, hX⟩ := mo_iff cs hM χ ha ha' hG hT
  have hf : Module.Finite ℝ (Quo χ a a' G T) := Module.Finite.equiv e.symm
  refine ⟨hf, ⟨_, (hX _).2 rfl, fun X h => (hX X).1 h⟩, fun X h => ?_⟩
  rw [(hX X).1 h, ← hP U D hU hD]; exact LinearEquiv.charpoly_conj _ _

/-- **Formula (8.1) for the printed operator.** SOURCE, HAND PROOF, FIDELITY: those of `family`, with `charpoly_mo` for the passage to the printed operator `Mo` on the printed quotient of the sum of the cut spaces. The equation is
`det(μ - Mo) = ∏_k ([q + 1]_μ - sin(q β_k)/sin β_k)` as an equation of polynomials in `μ`. -/
theorem family_printed {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (q : ℕ) (hq : q ≤ χ.order) (hev : Even q) (β : B → ℝ) (hβ : ∀ k, 0 < β k ∧ β k < Real.pi) (hΓ : (Gam M).charpoly = ∏ k, (X - C (2 * Real.cos (β k))))
    (a a' : B → B →₀ ℝ) (ha : Labels χ a (fun i => (sl χ 0 i, i))) (ha' : Labels χ a' (fun i => (sl χ q i, i))) (G : Matrix B B ℝ) (hG : IsWindow χ a a' G) :
    (∃! T : Module.End ℝ (CutSum χ a a' G), IsShift χ a a' G T) ∧ ∀ T : Module.End ℝ (CutSum χ a a' G), IsShift χ a a' G T →
      ∃ _ : Module.Finite ℝ (Quo χ a a' G T), (∃! X : Module.End ℝ (Quo χ a a' G T), IsMo χ a a' G T X) ∧ ∀ X : Module.End ℝ (Quo χ a a' G T), IsMo χ a a' G T X →
        X.charpoly = ∏ k, (Chebyshev.S ℝ (q : ℤ) - C (Real.sin (q * β k) / Real.sin (β k))) := by
  obtain ⟨l1, l2, -, h⟩ := (family M cs hM χ q hq hev β hβ hΓ).2 a a' ha ha'
  obtain ⟨hf, -, -, h⟩ := h G hG
  exact charpoly_mo M cs hM χ l1 l2 hG ⟨hf, h⟩

/-- **Example 4.6 for the printed operator.** SOURCE, HAND PROOF, FIDELITY: those of `example_A3`, with `charpoly_mo` for the passage to the printed operator `Mo` on the printed quotient of the sum of the cut spaces. -/
theorem example_A3_printed {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs) (h1 : χ.colour 1 = false) :
    (∃! T : Module.End ℝ (CutSum χ exC exD exG), IsShift χ exC exD exG T) ∧ ∀ T : Module.End ℝ (CutSum χ exC exD exG), IsShift χ exC exD exG T →
      ∃ _ : Module.Finite ℝ (Quo χ exC exD exG T), (∃! X : Module.End ℝ (Quo χ exC exD exG T), IsMo χ exC exD exG T X) ∧ ∀ X : Module.End ℝ (Quo χ exC exD exG T), IsMo χ exC exD exG T X →
        X.charpoly = (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 - 1) := by
  obtain ⟨-, ⟨-, l1⟩, ⟨-, l2⟩, hG, -, -, -, ⟨hf, -, -, h⟩, -⟩ := example_A3 cs χ h1
  exact charpoly_mo _ cs REM8.TA3.irr χ l1 l2 ((hG exG).2 rfl) ⟨hf, fun U D hU hD => (h U D hU hD).2⟩

end SHORTFAN
