/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1b
public import Library.Steps.P1c
public import Library.Steps.P1last
public import Library.Steps.P3a1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3P214N

open F1 F16 PRINTBR

attribute [local instance] F16.CPFVtx.linearOrder

/-- `W_f̄` for `f̄ = (∏ f)⁻¹ c`, `c = c_J c_J'`. -/
noncomputable abbrev Wbar {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) : Set W :=
  ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))

open Classical in
/-- **Proposition 2.14 of the earlier paper on the shellability of reflection-fixed complexes.**

Source. Remark 5.15 of "Cluster parking functions and the doubled cluster fan": the comparison with the complex of the noncrossing parking functions in the form with clusters and cosets.

Hand proof. This theorem puts together six facts; each is proved in another file.
(1) The product of a simple root with the point `lambda_b` of a label `b` is the coordinate of `b` with the sign of the colour. This is a direct calculation.
(2) The cluster complex in the two conventions is the same set of faces (a).
(3) The map that sends a face `f` with a coset of its parabolic subgroup to the set of the points over `f` is a bijection onto the faces, it keeps the order in both directions, and it commutes with `W` (b). Here the coset is well defined because
the points over `f` are fixed by exactly this subgroup. The product of the reflections of one colour is an involution, and this changes the representative `v` to `v c_J'`.
(4) The map carries the product of the two generators of the dihedral action to the reflection `F` of the complex (c). The two forms of the map agree, because they have the same value on each pair (face, coset).
(5) The change of the sign of all points is an isomorphism onto the complex of the other colouring, and it commutes with `W`, because the action is linear. With it the other generator goes to the reflection of the other colouring.
(6) So the partially ordered sets of the simplices that are kept by the two composed maps are the face posets of the two orbit complexes.

Fidelity. The remark is a text without a numbered formula; the theorem is a precise form of it, with more detail: the map is given, not only its existence. The bilinear form of the library is one half of the printed one, so a factor 2 occurs in the first
clause. Both reflections and all `w` are included. -/
def UNIT_P3P214N : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs),
      -- the vector of a label: `(α_i, λ_b) = b_i` for i in J and `-b_i` for i in J' (twice the library form is the form of the text)
      (∀ (b : B →₀ ℝ) (i : B), 2 * CoxeterMatrix.geometricForm M (simpleRoot i) (Printed.labelPoint χ b) =
        if χ.colour i = true then b i else -b i) ∧
      -- (a)
      F48.gammaJV χ = gammaC χ ∧
      ∃ Φ : Finset (B →₀ ℝ) × Set W → Finset (CPFVtx B),
        -- (b) the map, an isomorphism of posets onto the parking complex that commutes with W
        ((∀ f ∈ F48.gammaJV χ, ∀ v : W, Φ (f, coset v (Wbar cs χ f)) = Printed.pointsFace χ f (v * χ.prod false)) ∧
          Set.BijOn Φ (P1B.cpfJV cs χ) (↑(cpf cs χ) : Set (Finset (CPFVtx B))) ∧
          (∀ x ∈ P1B.cpfJV cs χ, ∀ y ∈ P1B.cpfJV cs χ, (Φ x ⊆ Φ y ↔ P1B.LeJV x y)) ∧
          ∀ (u : W), ∀ x ∈ P1B.cpfJV cs χ, (x.1, coset u x.2) ∈ P1B.cpfJV cs χ ∧
            Φ (x.1, coset u x.2) = (Φ x).image (act cs u)) ∧
        -- (c) it carries S R to F
        (∀ x ∈ P1B.cpfJV cs χ, P1C.srJV χ x ∈ P1B.cpfJV cs χ ∧ Φ (P1C.srJV χ x) = (Φ x).image (P1C.Fpt χ)) ∧
        -- the sign change: an isomorphism onto the complex of the other colouring that commutes with W; with it Φ carries S to F
        (Set.BijOn (fun s : Finset (CPFVtx B) => s.image P1C.negV) (↑(cpf cs χ) : Set (Finset (CPFVtx B)))
            (↑(cpf cs (P1C.swapC χ)) : Set (Finset (CPFVtx B))) ∧
          (∀ (u : W) (s : Finset (CPFVtx B)), (s.image (act cs u)).image P1C.negV = (s.image P1C.negV).image (act cs u)) ∧
          ∀ x ∈ P1B.cpfJV cs χ, P1C.sJV χ x ∈ P1B.cpfJV cs χ ∧
            (Φ (P1C.sJV χ x)).image P1C.negV = ((Φ x).image P1C.negV).image (P1C.Fpt (P1C.swapC χ))) ∧
        -- the posets of the simplices fixed by S R ∘ w and by S ∘ w are the face posets of K(F, w) for the matching colouring
        ∀ w : W,
          (∃ Θ : Finset (B →₀ ℝ) × Set W → Finset (AtomOf (CPFVtx B)),
            Set.BijOn Θ {x | x ∈ P1B.cpfJV cs χ ∧ P1C.srJV χ (x.1, coset w x.2) = x} ↑(Kfw cs χ Refl.SR w) ∧
            ∀ x ∈ {x | x ∈ P1B.cpfJV cs χ ∧ P1C.srJV χ (x.1, coset w x.2) = x},
            ∀ y ∈ {x | x ∈ P1B.cpfJV cs χ ∧ P1C.srJV χ (x.1, coset w x.2) = x}, (P1B.LeJV x y ↔ Θ x ⊆ Θ y)) ∧
          (∃ Θ : Finset (B →₀ ℝ) × Set W → Finset (AtomOf (CPFVtx B)),
            Set.BijOn Θ {x | x ∈ P1B.cpfJV cs χ ∧ P1C.sJV χ (x.1, coset w x.2) = x} ↑(Kfw cs (P1C.swapC χ) Refl.SR w) ∧
            ∀ x ∈ {x | x ∈ P1B.cpfJV cs χ ∧ P1C.sJV χ (x.1, coset w x.2) = x},
            ∀ y ∈ {x | x ∈ P1B.cpfJV cs χ ∧ P1C.sJV χ (x.1, coset w x.2) = x}, (P1B.LeJV x y ↔ Θ x ⊆ Θ y))

end P3P214N

namespace HXP3P214NAux

open F1 F16 PRINTBR Classical P3P214N

attribute [local instance] F16.CPFVtx.linearOrder

theorem main : UNIT_P3P214N := by
  intro B W _ _ M _ _ cs hirr χ
  obtain ⟨Φ, hval, hbij, hord, heq⟩ := P1B.unitProof_P1B B W M cs hirr χ
  obtain ⟨Ψ, hval', hSR, hneg, hS⟩ := P1C.unitProof_P1C.1 B W M cs hirr χ
  have hlast := P1LAST.unitProof_P1LAST B W M cs hirr χ
  have hagree : ∀ x ∈ P1B.cpfJV cs χ, Ψ x = Φ x := by
    rintro x ⟨f, hf, v, rfl⟩
    rw [hval f hf v, hval' f hf v]
  refine ⟨?_, ?_, Φ, ⟨?_, hbij, hord, ?_⟩, ?_, ⟨hneg, ?_, ?_⟩, hlast⟩
  · intro b i
    exact Printed.labelPoint_pairing cs χ b i
  · exact P1A.unitProof_P1A.1 B W M cs hirr χ
  · intro f hf v
    rw [hval f hf v]
    have hpt : ∀ b : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (v * χ.prod false) (Printed.labelPoint χ b) =
        CoxeterSystem.geometricRepresentation cs v (xv χ b) := by
      intro b
      unfold Printed.labelPoint
      rw [F16.Glue.geometricRepresentation_mul_apply, F39.SxSign.prod_apply_prod_apply]
    ext z
    simp only [Printed.pointsFace, Finset.mem_image, hpt]
  · intro u x hx
    exact heq u x hx
  · intro x hx
    obtain ⟨h1, h2⟩ := hSR x hx
    exact ⟨h1, by rw [← hagree _ h1, ← hagree _ hx]; exact h2⟩
  · intro u s
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun z _ => ?_
    simp [P1C.negV, act]
  · intro x hx
    obtain ⟨h1, h2⟩ := hS x hx
    exact ⟨h1, by rw [← hagree _ h1, ← hagree _ hx]; exact h2⟩

end HXP3P214NAux

theorem P3P214N.unitProof_P3P214N : P3P214N.UNIT_P3P214N := HXP3P214NAux.main
