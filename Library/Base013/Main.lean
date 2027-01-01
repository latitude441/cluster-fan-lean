/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue
public import Library.Base013.Eps
public import Library.Base013.Iotap
public import Library.Base013.Unfold
public import Library.Base013.OddHU
public import Library.Base013.CC
public import Library.Base013.RLine
public import Library.Base013.Comp
public import Library.Base013.Colour
public import Library.Base013.Dom

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13

attribute [local instance high] Finset.decidableDforallFinset

section EPS

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For every Coxeter system (no finiteness): if `s_i` and `s_j` are conjugate,
then `i` and `j` are joined by a walk of odd-labelled edges. -/
theorem lemmaEpsRes (cs : CoxeterSystem M W) {i j : B} (h : IsConj (cs.simple i) (cs.simple j)) :
    OddJoined M i j := by
  exact Eps.lemmaEpsRes cs h

end EPS

section IOTAP

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- If `W_K` is finite, then for every `i ∈ K`:
`ι_K i ∈ K` and `σ(w₀(K)) α_i = -α_{ι_K i}`. -/
theorem longest_simpleRoot_parabolic (cs : CoxeterSystem M W) (K : Set B)
    (hK : Finite (parabolic cs K)) {i : B} (hi : i ∈ K) :
    opp cs K i ∈ K ∧
      CoxeterSystem.geometricRepresentation cs (longest cs K) (simpleRoot i) =
        -simpleRoot (opp cs K i) := by
  exact Iotap.longest_simpleRoot_parabolic cs K hK hi

end IOTAP

section ODDHU

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- type-free. -/
theorem oddHU [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0) :
    ∃ (r : ℕ) (f : Fin (2 * r) → B), IsOddHUPath M (opp cs (K0 : Set B)) K0 r f := by
  exact OddHU.oddHU_of_eps cs χ K0 hconn hswap (fun _ _ h => lemmaEpsRes cs h)

theorem oddHU_cryst [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0)
    (hlab : ∀ i ∈ K0, ∀ j ∈ K0, i ≠ j → M i j ∈ ({2, 3, 4, 6} : Finset ℕ)) :
    ∃ (r : ℕ) (f : Fin (2 * r) → B),
      IsOddHUPath M (opp cs (K0 : Set B)) K0 r f ∧ IsLabel3Path M f := by
  obtain ⟨r, f, hf⟩ := oddHU cs χ K0 hconn hswap
  exact ⟨r, f, hf, Unfold.isLabel3Path_of_labels M _ K0 r f hf hlab⟩

end ODDHU

section CCK

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem lemmaCC_parabolic [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (hpar : ParabolicCoxeter cs (K0 : Set B)) :
    (Odd (χ.orderOn K0) ↔ ∀ i ∈ K0, χ.colour (opp cs (K0 : Set B) i) ≠ χ.colour i) ∧
      ((∀ i ∈ K0, χ.colour (opp cs (K0 : Set B) i) ≠ χ.colour i) ↔ IsColourSwap χ K0) ∧
      (Even (χ.orderOn K0) ↔ ∀ i ∈ K0, χ.colour (opp cs (K0 : Set B) i) = χ.colour i) := by
  exact CC.lemmaCC_parabolic cs χ K0 hconn hpar

theorem oddHU_h [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (hpar : ParabolicCoxeter cs (K0 : Set B))
    (hodd : Odd (χ.orderOn K0)) :
    ∃ (r : ℕ) (f : Fin (2 * r) → B), IsOddHUPath M (opp cs (K0 : Set B)) K0 r f := by
  have hcc := lemmaCC_parabolic cs χ K0 hconn hpar
  exact oddHU cs χ K0 hconn (hcc.2.1.mp (hcc.1.mp hodd))

end CCK

section RES

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem resU_p [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0)
    (hlab : ∀ i ∈ K0, ∀ j ∈ K0, i ≠ j → M i j ∈ ({2, 3, 4, 6} : Finset ℕ)) {a : B} (ha : a ∈ K0) :
    ∃ C1 : Finset B, (IsComponent M (K0.erase a) C1 ∧ Odd C1.card) ∧
      (∀ C : Finset B, IsComponent M (K0.erase a) C → Odd C.card → C = C1) ∧
      CoxeterSystem.geometricRepresentation cs (longest cs (C1 : Set B)) (simpleRoot a) =
        cStar a C1 ∧
      2 * CoxeterMatrix.geometricForm M (simpleRoot a)
          (CoxeterSystem.geometricRepresentation cs (longest cs (C1 : Set B)) (simpleRoot a)) = 1 := by
  obtain ⟨r, f, hf, hl⟩ := oddHU_cryst cs χ K0 hconn hswap hlab
  obtain ⟨hr, -, hrange, -⟩ := hf
  obtain ⟨C1, hC1, huniq, j, x, hj, hx, hxr, hxa⟩ :=
    Comp.exists_oddComponent M K0 r f hr hl hrange ha
  have haC : a ∉ C1 := fun h => by
    obtain ⟨⟨hsub, -⟩, -⟩ := hC1
    exact (Finset.mem_erase.mp (hsub h)).1 rfl
  have hd := Dom.longest_simpleRoot_path cs C1 x hx hxr (by omega) haC hxa
    (Glue.finite_parabolic cs _)
  exact ⟨C1, hC1, huniq, hd.1, hd.2⟩

/-- For every Coxeter system (no finiteness): if
`x 0, …, x (2 j - 2)` (`j ≥ 1`) is a simple-bond path (`IsLabel3Path`), then `σ(s_{x 0} ⋯ s_{x (2j-2)})` and
`σ(s_{x (2j-2)} ⋯ s_{x 0})` both map `c_X = α_{x 0} + α_{x 2} + ⋯ + α_{x (2j-2)}` to `-c_X`. -/
theorem resU_line_linear (cs : CoxeterSystem M W) {j : ℕ} (hj : 1 ≤ j) (x : Fin (2 * j - 1) → B)
    (hx : IsLabel3Path M x) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd (List.ofFn x)) (cX x) = -cX x ∧
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (List.ofFn x).reverse) (cX x) =
        -cX x := by
  exact RLine.resU_line_linear cs hj x hx

theorem resU_line_colour [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (K0 : Finset B) (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0)
    (hlab : ∀ i ∈ K0, ∀ j ∈ K0, i ≠ j → M i j ∈ ({2, 3, 4, 6} : Finset ℕ)) {a : B} (ha : a ∈ K0)
    (C1 : Finset B) (hC1 : IsComponent M (K0.erase a) C1) (hodd : Odd C1.card) :
    ∃ (j : ℕ) (x : Fin (2 * j - 1) → B), 1 ≤ j ∧ IsLabel3Path M x ∧ Set.range x = (C1 : Set B) ∧
      (∀ k : Fin (2 * j - 1), M a (x k) = if (k : ℕ) = 0 then 3 else 2) ∧
      cX x = ∑ i ∈ C1.filter (fun i => χ.colour i ≠ χ.colour a), simpleRoot i := by
  obtain ⟨r, f, hf, hl⟩ := oddHU_cryst cs χ K0 hconn hswap hlab
  obtain ⟨hr, -, hrange, -⟩ := hf
  obtain ⟨C2, -, huniq, j, x, hj, hx, hxr, hxa⟩ :=
    Comp.exists_oddComponent M K0 r f hr hl hrange ha
  have hC : C1 = C2 := huniq C1 hC1 hodd
  rw [← hC] at hxr
  exact ⟨j, x, hj, hx, hxr, hxa, Colour.cX_eq_sum_filter χ x hx hxa C1 hxr⟩

end RES

end F13
