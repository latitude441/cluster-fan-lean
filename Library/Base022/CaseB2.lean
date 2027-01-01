/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base022.Glue
public import Library.Base022.Defs
public import Library.Base022.Model

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F22

namespace CaseB2

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section PathCoords

variable {B : Type*}

/-- `c* (p s) = 1` at every node of an injective path. -/
theorem cStar_apply_path {n : ℕ} {p : Fin n → B} (hinj : Function.Injective p) (s : Fin n) :
    b2cStar p (p s) = 1 := by
  rw [Glue.b2cStar_eq_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · exact Glue.simpleRoot_apply_self (p s)
  · intro t _ hts
    exact Glue.simpleRoot_apply_of_ne (fun h => hts (hinj h).symm)

/-- `c* i = 0` off the path. -/
theorem cStar_apply_off {n : ℕ} {p : Fin n → B} {i : B} (hi : ∀ s, p s ≠ i) :
    b2cStar p i = 0 := by
  rw [Glue.b2cStar_eq_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero (fun t _ => Glue.simpleRoot_apply_of_ne (fun h => hi t h.symm))

/-- `y0 (p s) = 1` at an odd position of an injective path. -/
theorem yZero_apply_odd {n : ℕ} {p : Fin n → B} (hinj : Function.Injective p) {s : Fin n}
    (hs : Odd (s : ℕ)) : yZero p (p s) = 1 := by
  rw [Glue.yZero_eq_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem s (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)]
  · exact Glue.simpleRoot_apply_self (p s)
  · intro t _ hts
    exact Glue.simpleRoot_apply_of_ne (fun h => hts (hinj h).symm)

/-- `y0 (p s) = 0` at an even position of an injective path. -/
theorem yZero_apply_not_odd {n : ℕ} {p : Fin n → B} (hinj : Function.Injective p) {s : Fin n}
    (hs : ¬ Odd (s : ℕ)) : yZero p (p s) = 0 := by
  rw [Glue.yZero_eq_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun t ht => Glue.simpleRoot_apply_of_ne (fun h => ?_))
  have hst : s = t := hinj h
  subst hst
  exact hs (Finset.mem_filter.1 ht).2

/-- `y0 i = 0` off the path. -/
theorem yZero_apply_off {n : ℕ} {p : Fin n → B} {i : B} (hi : ∀ s, p s ≠ i) :
    yZero p i = 0 := by
  rw [Glue.yZero_eq_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero (fun t _ => Glue.simpleRoot_apply_of_ne (fun h => hi t h.symm))

end PathCoords

section PathColours

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- along a simple-bond path whose first node is black, the black nodes are the even positions
(`Glue.alternation` with `Glue.hc_of χ`). -/
theorem colour_eq_true_iff {cs : CoxeterSystem M W} (χ : Bicolouring cs) {q : ℕ}
    {p : Fin (2 * q + 2) → B} (hp : IsLabel3Path M p) (hp0 : χ.colour (p 0) = true)
    (s : Fin (2 * q + 2)) : χ.colour (p s) = true ↔ Even (s : ℕ) := by
  have h := Glue.alternation p hp χ.colour (Glue.hc_of χ) s.1 s.2 (by omega)
  have e0 : p ⟨0, by omega⟩ = p 0 := rfl
  rw [e0, hp0] at h
  exact h

/-- along such a path the white nodes are the odd positions. -/
theorem colour_eq_false_iff {cs : CoxeterSystem M W} (χ : Bicolouring cs) {q : ℕ}
    {p : Fin (2 * q + 2) → B} (hp : IsLabel3Path M p) (hp0 : χ.colour (p 0) = true)
    (s : Fin (2 * q + 2)) : χ.colour (p s) = false ↔ Odd (s : ℕ) := by
  rw [← Nat.not_even_iff_odd, ← colour_eq_true_iff χ hp hp0 s]
  cases χ.colour (p s) <;> simp

end PathColours

section Core

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (1) `t_{c (p 0)} = c_b` (`Model.prod_eq_tElt`), so `Fc* = σ(c_b) c*`; (3) coordinates and colours on the path; (4)-(5) `c*`, `sg` are not `±α_i`, so `Sphi` takes
its last branch; (6) `colPart χ false sg = 2 y0`, so `x_sg = y0` by `hS`; (7) `c_w y0 = -y0`; (8) `σ(w') x_sg = -x_sg`;
(9) `sg ∉ Π^(0)` and the vertex step `hV`. -/
theorem caseB2_core [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (q : ℕ)
    (hq : 1 ≤ q) (p : Fin (2 * q + 2) → B) (hp : IsLabel3Path M p) (hp0 : χ.colour (p 0) = true)
    (hB2 : CoxeterMatrix.geometricForm M (b2cStar p)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p)) < 0)
    (w' : W) (hw' : CoxeterSystem.geometricRepresentation cs w' (yZero p) = -yZero p)
    (hS : Defs.SPartFixS cs χ) (hV : Defs.VertexS cs χ) (sg : B →₀ ℝ)
    (hsg : sg = b2cStar p + CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p)) :
    Sphi χ (b2cStar p) = CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p) ∧
      sg ∈ positiveRoots cs ∧ sg ∈ aPos cs ∧ Sphi χ sg = sg ∧ xv χ sg = yZero p ∧
      CoxeterSystem.geometricRepresentation cs (χ.prod false) (yZero p) = -yZero p ∧
      CoxeterSystem.geometricRepresentation cs w' (xv χ sg) = -xv χ sg ∧
      Tmap χ Refl.S w' ⟨sg, yZero p⟩ = ⟨sg, yZero p⟩ ∧
      ({⟨sg, yZero p⟩} : Finset (CPFVtx B)) ∈ atoms (cpf cs χ) (Tmap χ Refl.S w') ∧
      ({AtomOf.emb (CPFVtx B) {⟨sg, yZero p⟩}} : Finset (AtomOf (CPFVtx B))) ∈ Kfw cs χ Refl.S w' := by
  have hinj : Function.Injective p := hp.1
  -- (1) `t_{c (p 0)} = c_b`, so `Fc* = σ(c_b) c*`
  have hT : tElt cs χ.colour (χ.colour (p 0)) = χ.prod true := by
    rw [hp0]
    exact (Model.prod_eq_tElt cs χ true).symm
  have hFc : b2Fc cs χ.colour p =
      CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p) := by
    rw [Glue.b2Fc_eq, hT]

  obtain ⟨-, -, -, -, -, hcase⟩ := Glue.b2_root_unconditional cs q hq p hp χ.colour (Glue.hc_of χ)
  rw [hFc] at hcase
  obtain ⟨-, -, hsgpos, hsgfix, hsgX⟩ := hcase hB2
  rw [hT] at hsgfix
  rw [← hsg] at hsgpos hsgfix hsgX
  -- (3) coordinates and colours on the path
  have hcolF : ∀ s : Fin (2 * q + 2), χ.colour (p s) = false ↔ Odd (s : ℕ) :=
    colour_eq_false_iff χ hp hp0
  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin (2 * q + 2), (i1 : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hp01 : p 0 ≠ p i1 := by
    intro h
    have h' := congrArg Fin.val (hinj h)
    have h0v : ((0 : Fin (2 * q + 2)) : ℕ) = 0 := rfl
    rw [h0v, hi1] at h'
    omega
  have hcol1 : χ.colour (p i1) = false := by
    rw [hcolF i1, hi1]
    exact ⟨0, rfl⟩
  have hcs0 : b2cStar p (p 0) = 1 := cStar_apply_path hinj 0
  have hcs1 : b2cStar p (p i1) = 1 := cStar_apply_path hinj i1
  have hwhite : ∀ i, χ.colour i = false → χ.colour i ≠ χ.colour (p 0) := by
    intro i hi
    rw [hi, hp0]
    exact Bool.false_ne_true
  have hsg1 : sg (p i1) = 2 := by
    rw [hsgX (p i1) (hwhite _ hcol1), hcs1]
    norm_num
  -- (4) `c*` is not `±α_i`, so `Sphi c* = c_b c*`
  have hcs_ne : ∀ i, b2cStar p ≠ simpleRoot i := by
    intro i h
    by_cases hi : p 0 = i
    · have h1 := hcs1
      rw [h, Glue.simpleRoot_apply_of_ne (fun e => hp01 (hi.trans e.symm))] at h1
      norm_num at h1
    · have h0 := hcs0
      rw [h, Glue.simpleRoot_apply_of_ne hi] at h0
      norm_num at h0
  have hcs_ne' : ∀ i, b2cStar p ≠ -simpleRoot i := by
    intro i h
    have h0 := hcs0
    rw [h, Finsupp.neg_apply] at h0
    have := Glue.isNonneg_simpleRoot i (p 0)
    linarith
  have hsphi_cs := Model.sphi_of_ne_simple χ hcs_ne hcs_ne'
  -- (5) `sg` is not `±α_i`, so `Sphi sg = c_b sg = sg`
  have hsg_ne : ∀ i, sg ≠ simpleRoot i := by
    intro i h
    have h1 := hsg1
    rw [h] at h1
    by_cases hi : p i1 = i
    · rw [hi, Glue.simpleRoot_apply_self] at h1
      norm_num at h1
    · rw [Glue.simpleRoot_apply_of_ne hi] at h1
      norm_num at h1
  have hsg_ne' : ∀ i, sg ≠ -simpleRoot i := by
    intro i h
    have h1 := hsg1
    rw [h, Finsupp.neg_apply] at h1
    have := Glue.isNonneg_simpleRoot i (p i1)
    linarith
  have hsphi_sg : Sphi χ sg = sg := (Model.sphi_of_ne_simple χ hsg_ne hsg_ne').trans hsgfix
  have haPos : sg ∈ aPos cs := (Glue.mem_aPos cs sg).2 (Or.inl hsgpos)

  have hcolPart : colPart χ false sg = (2 : ℝ) • yZero p := by
    ext i
    rw [Model.colPart_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hpath : ∃ s, p s = i
    · obtain ⟨s, rfl⟩ := hpath
      by_cases hw : χ.colour (p s) = false
      · rw [ite_eq_left hw, hsgX (p s) (hwhite _ hw), cStar_apply_path hinj s,
          yZero_apply_odd hinj ((hcolF s).1 hw)]
      · rw [ite_eq_right hw, yZero_apply_not_odd hinj (fun h => hw ((hcolF s).2 h))]
        norm_num
    · have hoff : ∀ s, p s ≠ i := fun s hs => hpath ⟨s, hs⟩
      rw [yZero_apply_off hoff]
      by_cases hw : χ.colour i = false
      · rw [ite_eq_left hw, hsgX i (hwhite _ hw), cStar_apply_off hoff]
      · rw [ite_eq_right hw]
        norm_num
  have hxv : xv χ sg = yZero p := by
    have h := hS sg hsgfix
    rw [hcolPart] at h
    ext i
    have hi := congrArg (fun v : B →₀ ℝ => v i) h
    simp only [Finsupp.smul_apply, smul_eq_mul] at hi
    linarith
  -- (7) `c_w y0 = -y0`
  have hcw : CoxeterSystem.geometricRepresentation cs (χ.prod false) (yZero p) = -yZero p := by
    apply Model.prod_apply_eq_neg cs χ
    intro i hi
    by_cases hpath : ∃ s, p s = i
    · obtain ⟨s, rfl⟩ := hpath
      by_contra hw
      exact hi (yZero_apply_not_odd hinj (fun h => hw ((hcolF s).2 h)))
    · exact absurd (yZero_apply_off (fun s hs => hpath ⟨s, hs⟩)) hi
  -- (8) `σ(w') x_sg = -x_sg`
  have hw'x : CoxeterSystem.geometricRepresentation cs w' (xv χ sg) = -xv χ sg := by
    rw [hxv]
    exact hw'
  -- (9) `sg ∉ Π^(0)`; the vertex step
  have hlev : sg ∉ lev χ 0 := by
    rw [Model.mem_lev_zero]
    rintro ⟨j, -, hj⟩
    exact hsg_ne' j hj
  exact ⟨hsphi_cs, hsgpos, haPos, hsphi_sg, hxv, hcw, hw'x,
    hV sg (yZero p) w' haPos hsphi_sg hlev hxv hcw hw'⟩

end Core

section CASEB2P

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Route:
`c*` and `σ` are not `±α_i` (two coordinates `1` at `p 0`, `p 1`; `σ (p 1) = 2`), so `Sphi` takes its last branch
(`Model.sphi_of_ne_simple`); `colPart χ false σ = 2 y0` (`Glue.alternation`: the white path nodes are the odd
positions), so `x_σ = y0` by `hS`; `c_w y0 = -y0` (`Model.prod_apply_eq_neg`); `σ ∉ Π^(0)` (`Model.mem_lev_zero`:
`σ ≥ 0`, `σ ≠ 0`); the last three conjuncts are `hV`. -/
theorem caseB2_path [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (q : ℕ)
    (hq : 1 ≤ q) (p : Fin (2 * q + 2) → B) (hp : IsLabel3Path M p) (hp0 : χ.colour (p 0) = true)
    (hB2 : CoxeterMatrix.geometricForm M (b2cStar p)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p)) < 0)
    (w' : W) (hw' : CoxeterSystem.geometricRepresentation cs w' (yZero p) = -yZero p)
    (hS : Defs.SPartFixS cs χ) (hV : Defs.VertexS cs χ) :
    let sg := b2cStar p + CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p)
    Sphi χ (b2cStar p) = CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p) ∧
      sg ∈ positiveRoots cs ∧ sg ∈ aPos cs ∧ Sphi χ sg = sg ∧ xv χ sg = yZero p ∧
      CoxeterSystem.geometricRepresentation cs (χ.prod false) (yZero p) = -yZero p ∧
      CoxeterSystem.geometricRepresentation cs w' (xv χ sg) = -xv χ sg ∧
      Tmap χ Refl.S w' ⟨sg, yZero p⟩ = ⟨sg, yZero p⟩ ∧
      ({⟨sg, yZero p⟩} : Finset (CPFVtx B)) ∈ atoms (cpf cs χ) (Tmap χ Refl.S w') ∧
      ({AtomOf.emb (CPFVtx B) {⟨sg, yZero p⟩}} : Finset (AtomOf (CPFVtx B))) ∈ Kfw cs χ Refl.S w' := by
  intro sg
  exact caseB2_core cs χ q hq p hp hp0 hB2 w' hw' hS hV sg rfl

end CASEB2P

end CaseB2

end F22
