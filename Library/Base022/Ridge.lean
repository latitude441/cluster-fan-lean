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

namespace Ridge

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section RidgeSizes

variable {B : Type*} [DecidableEq B]

/-- An enumeration `f : Fin n → B` of a finset `K` (`Set.range f = K`): `K` is the image of `univ` under `f`. -/
theorem image_univ_eq_of_range {n : ℕ} {f : Fin n → B} {K : Finset B} (hK : Set.range f = (K : Set B)) :
    Finset.univ.image f = K := by
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hK]

/-- An injective enumeration `f : Fin n → B` of a finset `K` (`Set.range f = K`): `K` has `n` elements. -/
theorem card_eq_of_range {n : ℕ} {f : Fin n → B} (hf : Function.Injective f) {K : Finset B}
    (hK : Set.range f = (K : Set B)) : K.card = n := by
  rw [← image_univ_eq_of_range hK, Finset.card_image_of_injective _ hf, Finset.card_fin]

end RidgeSizes

section RidgeLabels

variable {B : Type*} {M : CoxeterMatrix B}

/-- ODD-H-U with `r ≥ 2`: -/
theorem labels_of_isOddHUPath {ι : B → B} {K0 : Finset B} {r : ℕ} {f : Fin (2 * r) → B}
    (h : F13.IsOddHUPath M ι K0 r f) (hr : 2 ≤ r) :
    ∀ i ∈ K0, ∀ j ∈ K0, i ≠ j → M i j ∈ ({2, 3, 4, 6} : Finset ℕ) := by
  obtain ⟨-, -, hfrange, h2, h3, hmid, -⟩ := h
  have key : ∀ k l : Fin (2 * r), (k : ℕ) + 1 = l → M (f k) (f l) = 3 := by
    intro k l hkl
    by_cases hl : (l : ℕ) = r
    · rcases (hmid k l (by omega) hl).2 with h | h
      · exact h
      · omega
    · exact h3 k l hkl hl
  intro i hi j hj hij
  obtain ⟨k, rfl⟩ : i ∈ Set.range f := by rw [hfrange]; exact hi
  obtain ⟨l, rfl⟩ : j ∈ Set.range f := by rw [hfrange]; exact hj
  have hkl : k ≠ l := fun h => hij (by rw [h])
  by_cases h1 : (k : ℕ) + 1 = l
  · rw [key k l h1]; simp
  · by_cases h1' : (l : ℕ) + 1 = k
    · rw [M.symmetric, key l k h1']; simp
    · rw [h2 k l hkl h1 h1']; simp

end RidgeLabels

section RidgePath

variable {B : Type*} {M : CoxeterMatrix B}

/-- Prepending a node `a` off a simple-bond path `x` with `M a (x 0) = 3` and `M a (x k) = 2` for `k ≠ 0` gives a
simple-bond path `a, x 0, x 1, …`. -/
theorem isLabel3Path_cons {n : ℕ} {a : B} {x : Fin n → B} (hx : IsLabel3Path M x)
    (ha : a ∉ Set.range x) (hxa : ∀ k : Fin n, M a (x k) = if (k : ℕ) = 0 then 3 else 2) :
    IsLabel3Path M (Fin.cons a x : Fin (n + 1) → B) := by
  obtain ⟨hinj, h3, h2⟩ := hx
  refine ⟨Fin.cons_injective_iff.mpr ⟨ha, hinj⟩, ?_, ?_⟩
  · intro k l hkl
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
    · simp at hkl
    · simp only [Fin.val_zero, Fin.val_succ] at hkl
      have hl0 : (l : ℕ) = 0 := by omega
      rw [Fin.cons_zero, Fin.cons_succ, hxa l, ite_eq_left hl0]
    · simp only [Fin.val_zero, Fin.val_succ] at hkl
      omega
    · simp only [Fin.val_succ] at hkl
      rw [Fin.cons_succ, Fin.cons_succ]
      exact h3 k l (by omega)
  · intro k l hne hkl hlk
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
    · exact absurd rfl hne
    · simp only [Fin.val_zero, Fin.val_succ] at hkl
      have hl0 : (l : ℕ) ≠ 0 := by omega
      rw [Fin.cons_zero, Fin.cons_succ, hxa l, ite_eq_right hl0]
    · simp only [Fin.val_zero, Fin.val_succ] at hlk
      have hk0 : (k : ℕ) ≠ 0 := by omega
      rw [Fin.cons_zero, Fin.cons_succ, M.symmetric, hxa k, ite_eq_right hk0]
    · simp only [Fin.val_succ] at hkl hlk
      rw [Fin.cons_succ, Fin.cons_succ]
      exact h2 k l (fun h => hne (by rw [h])) (by omega) (by omega)

/-- `c*` of `Fin.cons a x` is `α_a + ∑_k α_{x k}`. -/
theorem b2cStar_cons {n : ℕ} (a : B) (x : Fin n → B) :
    b2cStar (Fin.cons a x : Fin (n + 1) → B) = simpleRoot a + ∑ k, simpleRoot (x k) := by
  rw [Glue.b2cStar_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- For an injective enumeration `x` of `C`, `∑_k α_{x k} = ∑_{i ∈ C} α_i`. -/
theorem sum_simpleRoot_of_range [DecidableEq B] {n : ℕ} {x : Fin n → B} (hx : Function.Injective x)
    {C : Finset B} (hxr : Set.range x = (C : Set B)) :
    ∑ k, simpleRoot (x k) = ∑ i ∈ C, simpleRoot i := by
  rw [← image_univ_eq_of_range hxr, Finset.sum_image hx.injOn]

/-- `c*` of `Fin.cons a x` is `cStar a C` for an injective enumeration `x` of `C`. -/
theorem b2cStar_cons_eq_cStar [DecidableEq B] {n : ℕ} (a : B) {x : Fin n → B} (hx : Function.Injective x)
    {C : Finset B} (hxr : Set.range x = (C : Set B)) :
    b2cStar (Fin.cons a x : Fin (n + 1) → B) = cStar a C := by
  rw [b2cStar_cons, sum_simpleRoot_of_range hx hxr]
  rfl

/-- `y0` of `Fin.cons a x` is `c_X` of `x` (`Model.yZero_eq_cX_tail`, `Fin.tail_cons`). -/
theorem yZero_cons {n : ℕ} (a : B) (x : Fin n → B) :
    yZero (Fin.cons a x : Fin (n + 1) → B) = cX x := by
  rw [Model.yZero_eq_cX_tail, Fin.tail_cons]

end RidgePath

section RidgeCore

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem caseB2_of_path [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hP : Defs.CaseB2P cs χ) (a : B) (C : Finset B) (y0 : B →₀ ℝ) (q : ℕ) (hq : 1 ≤ q)
    (p : Fin (2 * q + 2) → B) (hp : IsLabel3Path M p) (hp0 : χ.colour (p 0) = true)
    (hcS : b2cStar p = cStar a C) (hy : yZero p = y0)
    (hB2 : CoxeterMatrix.geometricForm M (cStar a C)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true) (cStar a C)) < 0) :
    let sg := cStar a C + CoxeterSystem.geometricRepresentation cs (χ.prod true) (cStar a C)
    ∀ w' : W, CoxeterSystem.geometricRepresentation cs w' y0 = -y0 →
      Sphi χ (cStar a C) = CoxeterSystem.geometricRepresentation cs (χ.prod true) (cStar a C) ∧
        sg ∈ positiveRoots cs ∧ sg ∈ aPos cs ∧ Sphi χ sg = sg ∧ xv χ sg = y0 ∧
        CoxeterSystem.geometricRepresentation cs (χ.prod false) y0 = -y0 ∧
        CoxeterSystem.geometricRepresentation cs w' (xv χ sg) = -xv χ sg ∧
        Tmap χ Refl.S w' ⟨sg, y0⟩ = ⟨sg, y0⟩ ∧
        ({⟨sg, y0⟩} : Finset (CPFVtx B)) ∈ atoms (cpf cs χ) (Tmap χ Refl.S w') ∧
        ({AtomOf.emb (CPFVtx B) {⟨sg, y0⟩}} : Finset (AtomOf (CPFVtx B))) ∈ Kfw cs χ Refl.S w' := by
  subst hy
  intro sg w' hw'
  have h := hP q hq p hp hp0 (by rw [hcS]; exact hB2) w' hw'
  rw [hcS] at h
  exact h

/-- The reduction over a variable length `n = 2 q + 1`: -/
theorem caseB2_cons [Finite W] [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hP : Defs.CaseB2P cs χ) {a : B} (haY : χ.colour a = true) (C : Finset B) (haC : a ∉ C)
    (q : ℕ) (hq : 1 ≤ q)
    (hB2 : CoxeterMatrix.geometricForm M (cStar a C)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true) (cStar a C)) < 0)
    (n : ℕ) (hn : n = 2 * q + 1) (x : Fin n → B) (hx : IsLabel3Path M x)
    (hxr : Set.range x = (C : Set B)) (hxa : ∀ k : Fin n, M a (x k) = if (k : ℕ) = 0 then 3 else 2)
    (y0 : B →₀ ℝ) (hxc : cX x = y0) :
    let sg := cStar a C + CoxeterSystem.geometricRepresentation cs (χ.prod true) (cStar a C)
    ∀ w' : W, CoxeterSystem.geometricRepresentation cs w' y0 = -y0 →
      Sphi χ (cStar a C) = CoxeterSystem.geometricRepresentation cs (χ.prod true) (cStar a C) ∧
        sg ∈ positiveRoots cs ∧ sg ∈ aPos cs ∧ Sphi χ sg = sg ∧ xv χ sg = y0 ∧
        CoxeterSystem.geometricRepresentation cs (χ.prod false) y0 = -y0 ∧
        CoxeterSystem.geometricRepresentation cs w' (xv χ sg) = -xv χ sg ∧
        Tmap χ Refl.S w' ⟨sg, y0⟩ = ⟨sg, y0⟩ ∧
        ({⟨sg, y0⟩} : Finset (CPFVtx B)) ∈ atoms (cpf cs χ) (Tmap χ Refl.S w') ∧
        ({AtomOf.emb (CPFVtx B) {⟨sg, y0⟩}} : Finset (AtomOf (CPFVtx B))) ∈ Kfw cs χ Refl.S w' := by
  subst hn
  have hax : a ∉ Set.range x := by rw [hxr]; exact haC
  have hp : IsLabel3Path M (Fin.cons a x : Fin (2 * q + 1 + 1) → B) := isLabel3Path_cons hx hax hxa
  have hp0 : χ.colour ((Fin.cons a x : Fin (2 * q + 1 + 1) → B) 0) = true := by
    rw [Fin.cons_zero]; exact haY
  have hcS : b2cStar (Fin.cons a x : Fin (2 * q + 1 + 1) → B) = cStar a C :=
    b2cStar_cons_eq_cStar a hx.1 hxr
  have hy : yZero (Fin.cons a x : Fin (2 * q + 1 + 1) → B) = y0 := by rw [yZero_cons]; exact hxc
  exact caseB2_of_path cs χ hP a C y0 q hq (Fin.cons a x) hp hp0 hcS hy hB2

end RidgeCore

section CASEB2R

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Route: `Glue.resU_line_colour` then gives the odd
chain `x : Fin (2 j - 1) → B` of `C` (`2 j - 1 = 2 q + 1`), `M a (x 0) = 3`, `M a (x k) = 2` for `k ≠ 0`, `cX x = y0`;
the path `p = Fin.cons a x'` (`x'` = `x` re-indexed to `Fin (2 q + 1)`) is a simple-bond path of `2 q + 2` nodes with
`p 0 = a` black, `b2cStar p = cStar a C` and `yZero p = cX x' = y0` (`Model.yZero_eq_cX_tail`); then `hP`. -/
theorem caseB2_ridge [Finite W] [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (K0 : Finset B) (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0) {a : B} (ha : a ∈ K0)
    (haY : χ.colour a = true) (C : Finset B) (hC : IsComponent M (K0.erase a) C) (q : ℕ) (hq : 1 ≤ q)
    (hcard : C.card = 2 * q + 1)
    (hB2 : CoxeterMatrix.geometricForm M (cStar a C)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true) (cStar a C)) < 0)
    (hP : Defs.CaseB2P cs χ) :
    let y0 := ∑ i ∈ C.filter (fun i => χ.colour i ≠ χ.colour a), simpleRoot i
    let sg := cStar a C + CoxeterSystem.geometricRepresentation cs (χ.prod true) (cStar a C)
    ∀ w' : W, CoxeterSystem.geometricRepresentation cs w' y0 = -y0 →
      Sphi χ (cStar a C) = CoxeterSystem.geometricRepresentation cs (χ.prod true) (cStar a C) ∧
        sg ∈ positiveRoots cs ∧ sg ∈ aPos cs ∧ Sphi χ sg = sg ∧ xv χ sg = y0 ∧
        CoxeterSystem.geometricRepresentation cs (χ.prod false) y0 = -y0 ∧
        CoxeterSystem.geometricRepresentation cs w' (xv χ sg) = -xv χ sg ∧
        Tmap χ Refl.S w' ⟨sg, y0⟩ = ⟨sg, y0⟩ ∧
        ({⟨sg, y0⟩} : Finset (CPFVtx B)) ∈ atoms (cpf cs χ) (Tmap χ Refl.S w') ∧
        ({AtomOf.emb (CPFVtx B) {⟨sg, y0⟩}} : Finset (AtomOf (CPFVtx B))) ∈ Kfw cs χ Refl.S w' := by
  intro y0 sg

  obtain ⟨r, f, hodd⟩ := Glue.oddHU cs χ K0 hconn hswap
  have hodd' := hodd
  obtain ⟨-, hfinj, hfrange, -, -, -, -⟩ := hodd'

  have hK0card : K0.card = 2 * r := card_eq_of_range hfinj hfrange
  have hCsub : C ⊆ K0.erase a := hC.1
  have hCle : C.card ≤ (K0.erase a).card := Finset.card_le_card hCsub
  rw [Finset.card_erase_of_mem ha, hK0card, hcard] at hCle
  have hr2 : 2 ≤ r := by omega

  have hlab := labels_of_isOddHUPath hodd hr2
  have hoddC : Odd C.card := by rw [hcard]; exact odd_two_mul_add_one q

  obtain ⟨j, x, -, hx, hxr, hxa, hxc⟩ :=
    Glue.resU_line_colour cs χ K0 hconn hswap hlab ha C hC hoddC
  have hxcard : C.card = 2 * j - 1 := card_eq_of_range hx.1 hxr
  have haC : a ∉ C := fun h => (Finset.mem_erase.mp (hCsub h)).1 rfl
  exact caseB2_cons cs χ hP haY C haC q hq hB2 (2 * j - 1) (by omega) x hx hxr hxa y0 hxc

end CASEB2R

end Ridge

end F22
