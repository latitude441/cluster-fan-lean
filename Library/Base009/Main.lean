/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base009.L0
public import Library.Base009.Plane
public import Library.Base009.Angle
public import Library.Base009.Word
public import Library.Base009.Iota
public import Library.Base009.EO
public import Library.Base009.CarterRoot
public import Library.Base009.Carter
public import Library.Base009.CarterB

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F9

attribute [local instance high] Finset.decidableDforallFinset

/-! ## The theorems -/

section IOTA

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `σ(w₀) α_i = -α_{ι i}`. -/
theorem longest_simpleRoot [Finite W] (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) := by
  exact Iota.longest_simpleRoot' cs i

theorem opp_univ_involutive [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      ∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j := by
  exact Iota.opp_univ_involutive' cs

end IOTA

section L0

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem lemma0_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v = v) :
    v = 0 := by
  exact L0.lemma0_fix' cs χ v hv

/-- if `h = orderOf (c_b c_w)` is odd, then the
rank `|B|` is even. -/
theorem lemma0_even_card [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hodd : Odd χ.order) : Even (Fintype.card B) := by
  exact L0.lemma0_even_card' cs χ hodd

end L0

section AW

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- the alternating
products of `h` factors starting with `c_b` and starting with `c_w` both equal `w₀`. -/
theorem lemmaAW_word [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : χ.AWWord := by
  classical
  rcases Plane.exists_plane' cs hirr χ with h1 | ⟨a, b, μ, hP, -⟩
  · exact (Word.awWord_rank_one' cs χ h1).1
  · obtain ⟨p, -, rfl⟩ := Angle.angle' cs χ hP
    exact (Word.awWord_of_plane' cs χ hP).1

theorem lemmaAW_perron [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    IsPerronValue (cosMatrix M) (Real.cos (Real.pi / (χ.order : ℝ))) := by
  rcases Plane.exists_plane' cs hirr χ with h1 | ⟨a, b, μ, hP, hμ⟩
  · rw [(Word.awWord_rank_one' cs χ h1).2]
    exact Plane.perron_rank_one' M h1
  · obtain ⟨p, -, rfl⟩ := Angle.angle' cs χ hP
    rw [(Word.awWord_of_plane' cs χ hP).2]
    exact hμ

end AW

section CC

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `h` is even
iff `ι` preserves both colour classes; `h` is odd iff `ι` swaps them; if `h` is odd, `ι` fixes no node
and `|B|` is even. -/
theorem lemmaCC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) := by
  have := hirr.1
  exact Glue.cc_of_awWord cs χ (lemmaAW_word cs hirr χ)

end CC

section PAR

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- if `|B|` is odd, then
`h` is even and `ι` preserves the colour classes. -/
theorem lemmaPAR_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hodd : Odd (Fintype.card B)) :
    Even χ.order ∧ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i := by
  have heven : Even χ.order := by
    rcases Nat.even_or_odd χ.order with h | h
    · exact h
    · exact absurd (lemma0_even_card cs χ h) (Nat.not_even_iff_odd.mpr hodd)
  exact ⟨heven, (lemmaCC cs hirr χ).1.mp heven⟩

/-- `|B|` is odd, `h` is even and `ι`
preserves the colour classes. -/
theorem lemmaPAR_isometry [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hg : ∀ u v, CoxeterMatrix.geometricForm M (g u) (g v) = CoxeterMatrix.geometricForm M u v)
    (hfix : Module.finrank ℝ (LinearMap.ker (g - LinearMap.id)) = 1)
    (hneg : ∀ v, g v = -v → v = 0) :
    Odd (Fintype.card B) ∧ Even χ.order ∧ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i := by
  have hodd : Odd (Fintype.card B) := L0.odd_card_of_isometry' cs g hg hfix hneg
  exact ⟨hodd, lemmaPAR_cox cs hirr χ hodd⟩

end PAR

section EO

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- for every
`w ∈ W` (an element of the group, not an arbitrary linear map), if `σ(w)` fixes no nonzero vector then no
nonzero `v` has `σ(w) v = -v`. -/
theorem lemmaEO [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hodd : Odd χ.order) (w : W)
    (hfix : ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w v = v → v = 0)
    (v : B →₀ ℝ) (hv : CoxeterSystem.geometricRepresentation cs w v = -v) : v = 0 := by
  exact EO.lemmaEO' cs (fun i => longest_simpleRoot cs i) ((lemmaCC cs hirr χ).2.2.1 hodd) w hfix
    v hv

end EO

section CARTER

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem carter_reflLength [Finite W] (cs : CoxeterSystem M W) (w : W) :
    reflLength cs w =
      Module.finrank ℝ (LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) := by
  exact Carter.carter_reflLength' cs (CarterRoot.exists_root_perp_fix' cs) w

theorem carter_reflLength_add_finrank_ker [Fintype B] [Finite W] (cs : CoxeterSystem M W) (w : W) :
    reflLength cs w +
        Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) =
      Fintype.card B := by
  exact Carter.carter_reflLength_add_finrank_ker' cs
    (CarterRoot.exists_root_perp_fix' cs) w

/-- the product `t 0 * ⋯ * t (k-1)` has reflection length `k` iff the roots are
linearly independent (as a family). -/
theorem carter_reduced_iff_linearIndependent [Finite W] (cs : CoxeterSystem M W) {k : ℕ}
    (t : Fin k → W) (β : Fin k → B →₀ ℝ) (hβ : ∀ j, IsPosRootOf cs (t j) (β j)) :
    reflLength cs (List.ofFn t).prod = k ↔ LinearIndependent ℝ β := by
  exact CarterB.carter_reduced_iff' cs (fun w => carter_reflLength cs w) t β hβ

end CARTER

end F9
