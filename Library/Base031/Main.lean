/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.Glue
public import Library.Base031.Orbit
public import Library.Base031.Dom
public import Library.Base031.SplitDefs
public import Library.Base031.Depth
public import Library.Base031.CM
public import Library.Base031.CMSel
public import Library.Base031.Filt
public import Library.Base031.Split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

attribute [local instance high] Finset.decidableDforallFinset

open F1

section TWINNEG

/-- Q (1 - PQ)^{-1} = -P (1 - QP)^{-1}"; for linear
involutions `P`, `Q` of a module over a ring with `1 - PQ` injective, `y - PQ y = r` and `y' - QP y' = r` give
`P y' = -(Q y)`, i.e. The library has `ℝ` and `1 - c` invertible; any ring and injectivity only is a strict generalisation. -/
theorem twinNeg {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] (P Q : V →ₗ[K] V)
    (hP : P.comp P = LinearMap.id) (hQ : Q.comp Q = LinearMap.id)
    (hinj : Function.Injective ((LinearMap.id : V →ₗ[K] V) - P.comp Q)) (r y y' : V)
    (hy : y - P (Q y) = r) (hy' : y' - Q (P y') = r) : P y' = -(Q y) := by
  have hP' : ∀ v, P (P v) = v := fun v => LinearMap.congr_fun hP v
  have hQ' : ∀ v, Q (Q v) = v := fun v => LinearMap.congr_fun hQ v
  apply hinj
  show P y' - P (Q (P y')) = -(Q y) - P (Q (-(Q y)))
  rw [map_neg, map_neg, hQ', ← map_sub, hy', ← hy, map_sub, hP']
  abel

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for finite `W` (reducible allowed) and every bicolouring `χ`, with `P = σ(c_b)`, `Q = σ(c_w)` (colouring 1:
white = `Q`-class, `c = c_b c_w = PQ`; colouring 2, the colours exchanged: `c = c_w c_b = QP`): if
`y - σ(c_b c_w) y = r` and `y' - σ(c_w c_b) y' = r`, then `σ(c_b) y' = -σ(c_w) y`, i.e. `ξ^(2)_r = -ξ^(1)_r`. -/
theorem twinNeg_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (r y y' : B →₀ ℝ)
    (hy : y - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y = r)
    (hy' : y' - CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) y' = r) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true) y' =
      -CoxeterSystem.geometricRepresentation cs (χ.prod false) y := by
  have hmul : ∀ a b : W, CoxeterSystem.geometricRepresentation cs (a * b) =
      (CoxeterSystem.geometricRepresentation cs a).comp (CoxeterSystem.geometricRepresentation cs b) := by
    intro a b
    rw [map_mul, Module.End.mul_eq_comp]
  have hinj := (Glue.one_sub_cox_bijective cs χ).1
  rw [hmul] at hinj hy hy'
  exact twinNeg _ _ (Glue.geometricRepresentation_prod_comp_self cs χ true)
    (Glue.geometricRepresentation_prod_comp_self cs χ false) hinj r y y' hy hy'

end TWINNEG

section ORBITGLUE

variable {X G : Type*} [Group G] [MulAction G X]

/-- an element `g` of a group acting
on the vertices of a graph `Γ` by a graph automorphism (`g • x ~ g • y ↔ x ~ y`) preserves reachability both ways,
so `[x] ↦ [g • x]` is a well-defined permutation of the connected components (with inverse `[x] ↦ [g⁻¹ • x]`). -/
theorem orbitGlue_reach (Γ : SimpleGraph X) (g : G) (hg : ∀ x y, Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (x y : X) : Γ.Reachable (g • x) (g • y) ↔ Γ.Reachable x y := by
  exact Orbit.orbitGlue_reach Γ g hg x y

/-- `Z` a set of group
elements each acting by a graph automorphism (`hZ`) with `zK ∩ K ≠ ∅` (`hmeet`); the group they generate is
`Subgroup.closure Z`; every `v ∈ V₀` has a translate `g • v ∈ K` with `g ∈ Subgroup.closure Z` (`hV₀`: `K` meets the
orbit of `v`). Then every `v ∈ V₀` lies in `K`. -/
theorem orbitGlue (Γ : SimpleGraph X) (Z : Set G)
    (hZ : ∀ z ∈ Z, ∀ x y, Γ.Adj (z • x) (z • y) ↔ Γ.Adj x y) (K : Γ.ConnectedComponent)
    (hmeet : ∀ z ∈ Z, ∃ x, Γ.connectedComponentMk x = K ∧ Γ.connectedComponentMk (z • x) = K)
    (V₀ : Set X) (hV₀ : ∀ v ∈ V₀, ∃ g ∈ Subgroup.closure Z, Γ.connectedComponentMk (g • v) = K) :
    ∀ v ∈ V₀, Γ.connectedComponentMk v = K := by
  exact Orbit.orbitGlue Γ Z hZ K hmeet V₀ hV₀

end ORBITGLUE

section ODDSWAP

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- if h is odd, iota
maps C' onto D'"; `h` even ⇒ `ι` keeps every colour; `h` odd ⇒ `ι`
changes every colour. -/
theorem oddSwap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order → ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order → ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) := by
  exact ⟨(Glue.cc cs hirr χ).1.mp, (Glue.cc cs hirr χ).2.1.mp⟩

theorem oddSwap_onto [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hodd : Odd χ.order) (b : Bool) :
    opp cs Set.univ '' {i | χ.colour i = b} = {i | χ.colour i = !b} := by
  have hflip := (Glue.cc cs hirr χ).2.1.mp hodd
  have hinv := (Glue.opp_univ_spec cs).1
  ext i
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Bool.eq_not, ← hj]
    exact hflip j
  · intro hi
    refine ⟨opp cs Set.univ i, ?_, hinv i⟩
    have h := hflip i
    rw [hi] at h
    have h2 := Bool.eq_not.mpr h
    rwa [Bool.not_not] at h2

/-- for finite irreducible
`W` and every bicolouring with `h` odd, the rank `|B|` is even. -/
theorem oddSwap_card [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hodd : Odd χ.order) : Even (Fintype.card B) := by
  exact (Glue.cc cs hirr χ).2.2.2 hodd

end ODDSWAP

section DOMCOUNT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- = (N(z) - 1) + 0":
for finite `W`, a legal step lowers `N` by exactly one. -/
theorem negCount_step [Finite W] (cs : CoxeterSystem M W) (z : B →₀ ℝ) (i : B)
    (hi : CoxeterMatrix.geometricForm M (simpleRoot i) z < 0) :
    negCount cs (CoxeterSystem.geometricRepresentation cs (cs.simple i) z) + 1 = negCount cs z := by
  exact Dom.negCount_step cs z i hi

/-- for finite `W`,
`N(z) = 0` iff `z` is dominant (`B(α_i, z) ≥ 0` for every `i`). -/
theorem negCount_eq_zero_iff [Finite W] (cs : CoxeterSystem M W) (z : B →₀ ℝ) :
    negCount cs z = 0 ↔ ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) z := by
  exact Dom.negCount_eq_zero_iff cs z

/-- for finite `W`, every legal
run `l` from `z` satisfies `|l| + N(end) = N(z)`; in particular no legal run has more than `N(z)` steps. -/
theorem domRun_length [Finite W] (cs : CoxeterSystem M W) (z : B →₀ ℝ) (l : List B)
    (hl : IsDomRun cs z l) : l.length + negCount cs (domEnd cs z l) = negCount cs z := by
  exact Dom.domRun_length cs z l hl

/-- the procedure runs to a dominant vector: for finite `W`, from
every `z` some legal run of exactly `N(z)` steps ends at a dominant vector. -/
theorem domRun_exists [Finite W] (cs : CoxeterSystem M W) (z : B →₀ ℝ) :
    ∃ l, IsDomRun cs z l ∧ l.length = negCount cs z ∧
      ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) (domEnd cs z l) := by
  exact Dom.domRun_exists cs z

/-- stops after exactly N(z) steps, at a z' with
B(alpha_i, z') >= 0 for all i"; -/
theorem domRun_length_of_dominant [Finite W] (cs : CoxeterSystem M W) (z : B →₀ ℝ) (l : List B)
    (hl : IsDomRun cs z l)
    (hdom : ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) (domEnd cs z l)) :
    l.length = negCount cs z := by
  have h1 := Dom.domRun_length cs z l hl
  have h2 := (Dom.negCount_eq_zero_iff cs (domEnd cs z l)).mpr hdom
  omega

end DOMCOUNT

section DEPTHDEL

variable {V : Type} [LinearOrder V]

/-- `Δ - I` is `Δ[univ \ I]`. -/
theorem depthDel [Fintype V] (Δ : Finset (Finset V)) (d : ℤ) (hD : IsDepthGe Δ d) (I : Finset V)
    (hI : IsIndependent Δ I) : IsDepthGe (induced Δ (Finset.univ \ I)) (d - 1) := by
  exact Depth.depthDel Δ d hD I hI

/--
deleting the union of a list of `r` independent sets of `Δ` leaves depth `≥ d - r`. -/
theorem depthDel_iter [Fintype V] (Δ : Finset (Finset V)) (d : ℤ) (hD : IsDepthGe Δ d)
    (Is : List (Finset V)) (hI : ∀ I ∈ Is, IsIndependent Δ I) :
    IsDepthGe (induced Δ (Finset.univ \ Is.foldr (· ∪ ·) ∅)) (d - Is.length) := by
  exact Depth.depthDel_iter Δ d hD Is hI

/-- `Δ` is CM over `ℤ` iff it has depth `≥ dim Δ + 1`. Both sides force purity (CM complexes are
pure; at a facet `s` the link is `{∅}` with `H~_{-1} = ℤ`, so depth `≥ dim Δ + 1` forces `|s| = dim Δ + 1`), so
this is the library's equivalence, purity included, without a purity hypothesis. -/
theorem isCM_iff_isDepthGe (Δ : Finset (Finset V)) : IsCM Δ ↔ IsDepthGe Δ (dim Δ + 1) := by
  exact CM.isCM_iff_isDepthGe Δ

/-- Z) = 0 for i < m - r (and the same in every link)": for `Δ`
CM over `ℤ` and the union of `r` independent sets deleted, the rest has depth `≥ dim Δ + 1 - r` (its empty-face
clause is `H~_i(Δ[V']) = 0` for `i < dim Δ - r`; the other faces give the links). -/
theorem depthDel_isCM [Fintype V] (Δ : Finset (Finset V)) (hCM : IsCM Δ) (Is : List (Finset V))
    (hI : ∀ I ∈ Is, IsIndependent Δ I) :
    IsDepthGe (induced Δ (Finset.univ \ Is.foldr (· ∪ ·) ∅)) (dim Δ + 1 - Is.length) := by
  exact Depth.depthDel_iter Δ (dim Δ + 1) ((CM.isCM_iff_isDepthGe Δ).mp hCM) Is hI

end DEPTHDEL

section SPLITSEL

variable {V : Type} [LinearOrder V]

/-- For a face beta of K[V_B] (beta = empty allowed) let L_beta := {alpha <= V_A : alpha u beta in K} ... If
H~_i(L_beta) = 0 for every beta and every i < D - |beta|, then H~_i(K) = 0 for i < D";
`V_B = VB`, `V_A = univ \ VB`, `L_β = (lk_K β)[V_A]` (for `β ∈ K`, `β ⊆ V_B`, a face `α ⊆ V_A` is disjoint from
`β`, and `α ∪ β ∈ K` makes `α` a face). `D : ℤ` (for `D < 0` both sides only involve degrees `≤ -2`, where
homology is trivial). -/
theorem crossFilt [Fintype V] (K : Finset (Finset V)) (hK : IsComplex K) (VB : Finset V) (D : ℤ)
    (h : ∀ β ∈ K, β ⊆ VB → ∀ i : ℤ, i < D - (β.card : ℤ) →
      Subsingleton (homology (induced (link K β) (Finset.univ \ VB)) i)) :
    ∀ i : ℤ, i < D → Subsingleton (homology K i) := by
  exact Filt.crossFilt K hK VB D h

/-- Then Delta[V_C] (the full subcomplex on V_C) is pure of dimension d - 1 - e and CM over
Z"; `V_C = univ \ VD`. No balancedness or colouring. -/
theorem splitSel [Fintype V] (Δ : Finset (Finset V)) (d : ℕ) (hCM : IsCM Δ) (hp : IsPure Δ)
    (hdim : dim Δ = (d : ℤ) - 1) (VD : Finset V) (e : ℕ) (he : ∀ s ∈ facets Δ, (s ∩ VD).card = e) :
    IsCM (induced Δ (Finset.univ \ VD)) ∧ IsPure (induced Δ (Finset.univ \ VD)) ∧
      dim (induced Δ (Finset.univ \ VD)) = (d : ℤ) - 1 - e := by
  exact CM.splitSel_of_lv Split.splitLV Δ d hCM hp hdim VD e he

end SPLITSEL

end F31
