/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fusslem
public import Library.Steps.P4nfeven
public import Library.Steps.B3rank

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EXA3
open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder F16.CPFVtx.linearOrder

/-! ### The setting -/

/-- the setting of the example: `W = 𝔖₄`, `s_i` the transposition of the letters `i` and `i + 1`, `I_0 = {2}` and `I_1 = {1, 3}`. Here the nodes and the letters are counted from `0`:
the node `i : Fin 3` is the node `i + 1` of the print, and the letter `z : Fin 4` is the label `z + 1` of the print. -/
def IsA3 (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : Bicolouring cs) : Prop :=
  (∀ i : Fin 3, cs.simple i = Equiv.swap i.castSucc i.succ) ∧ ∀ i : Fin 3, χ.colour i = decide (i ≠ 1)

/-- the coordinates in `ℝ⁴`: `α_i = e_i - e_(i+1)` -/
noncomputable def crd (v : Fin 3 →₀ ℝ) (z : Fin 4) : ℝ := ∑ i : Fin 3, v i * ((if z = i.castSucc then 1 else 0) - (if z = i.succ then 1 else 0))

/-- `e_A ∈ V` in the basis of the simple roots; -/
noncomputable def eA (A : Finset (Fin 4)) : Fin 3 →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun i => ∑ z : Fin 4, if z ≤ i.castSucc then ((if z ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / 4) else 0

/-- the vertex `v` of `CPF(W)` is the class `[x; e_A]`, `x = (t, i)`: `ρ_1(v) = exp(πi t/6) e_A` (pair of the real and the imaginary part). -/
def IsCl {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} (χ : Bicolouring cs) (v : FussVtx (Fin 3)) (x : ℤ × Fin 3) (A : Finset (Fin 4)) : Prop :=
  v ∈ verts (cpfL cs χ 1) ∧ ray χ 1 false v = rotL (Fin 3) (Real.pi * (x.1 : ℝ) / 6) (eA A, 0)

/-- `h = 4`; the coordinates of `e_A`; `e_(A^c) = -e_A`; `ω_i = e_{1, …, i}`; `w e_A = e_(wA)`; the six vectors `l_x` and the two roots `d_x` of the text.

Source. Example 13.6 of the paper on the doubled cluster fan, the coordinates.

Hand proof. For W the symmetric group of degree 4, V is the space of vectors in R^4 with coordinate sum 0. For a
proper nonempty subset A of the four letters, e_A is the vector of the indicator of A minus its mean. The coordinate
map is injective, and e_(A^c) = -e_A since the indicators of A and A^c have sum (1,1,1,1). The weight omega_i is e_A
for the set A of the first i letters, and the permutation w sends e_A to e_(wA). The products F_t of the simple
reflections are permutations, so each l_x = F_t omega_i is an e_A; the six values in the text are found by multiplying
the permutations. The two vectors d_x of the text are computed in coordinates in the same way.

Fidelity. The nodes are numbered 0, 1, 2 for the printed 1, 2, 3, and the letters 0 to 3 for the printed 1 to 4. The
statement includes that such a Coxeter system exists.
-/
def VECTORS : Prop :=
  (∃ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : Bicolouring cs), IsA3 cs χ) ∧ F16.IsIrreducible (CoxeterMatrix.A 3) ∧
  ∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : Bicolouring cs), IsA3 cs χ →
    χ.order = 4 ∧ (∀ v, ∑ z, crd v z = 0) ∧ Function.Injective crd ∧ (∀ A z, crd (eA A) z = (if z ∈ A then 1 else 0) - (A.card : ℝ) / 4) ∧ (∀ A, eA Aᶜ = -eA A) ∧
    (∀ i : Fin 3, TWM.fundW (CoxeterMatrix.A 3) i = eA (Finset.univ.filter fun z => z ≤ i.castSucc)) ∧
    (∀ (w : Equiv.Perm (Fin 4)) (A : Finset (Fin 4)), F16.CoxeterSystem.geometricRepresentation cs w (eA A) = eA (A.image w)) ∧
    lv χ (0, 1) = eA {0, 1} ∧ lv χ (1, 0) = eA {0} ∧ lv χ (1, 2) = eA {0, 1, 2} ∧ lv χ (2, 1) = eA {0, 2} ∧ lv χ (3, 2) = eA {0, 2, 3} ∧ lv χ (5, 0) = eA {3} ∧
    crd (dv χ (1, 0)) = ![1, 0, -1, 0] ∧ crd (dv χ (3, 2)) = ![1, -1, 0, 0]

/-! ### The labelled dissections of a hexagon with the corners `ℤ/6` -/

/-- the `n` consecutive corners `k, k + 1, …, k + n - 1` -/
def sd (k : ZMod 6) (n : ℕ) : Finset (ZMod 6) := (Finset.range n).image fun j : ℕ => k + (j : ZMod 6)

/-- the diagonal of a place `(t, i)` (`i` the node of the print, `x.2 + 1` here), given by its two sides: the ends are `(t - i)/2` and `(t + i)/2 + 1`; one side has the `i + 2` corners
from `(t - i)/2` to `(t + i)/2 + 1`, the other side has the `6 - i` corners from `(t + i)/2 + 1` to `(t - i)/2` -/
def dgA (x : ℤ × Fin 3) : ZMod 6 := (((x.1 - ((x.2 : ℕ) + 1 : ℤ)) / 2 : ℤ) : ZMod 6)
def dgB (x : ℤ × Fin 3) : ZMod 6 := (((x.1 + ((x.2 : ℕ) + 1 : ℤ)) / 2 + 1 : ℤ) : ZMod 6)
def dg (x : ℤ × Fin 3) : Finset (Finset (ZMod 6)) := {sd (dgA x) (x.2 + 3), sd (dgB x) (5 - x.2)}

/-- the labelled diagonal of `[(t, i); e_A]`: the side with `i + 2` corners gets the labels in `A`, the other side gets the labels in `A^c` -/
def ldg (x : ℤ × Fin 3) (A : Finset (Fin 4)) : Finset (Finset (ZMod 6) × Finset (Fin 4)) := {(sd (dgA x) (x.2 + 3), A), (sd (dgB x) (5 - x.2), Aᶜ)}

/-- all diagonals: the pairs of the two sides, with `i + 2` and `6 - i` corners, `i = 1, 2, 3` -/
def Dgs : Finset (Finset (Finset (ZMod 6))) := Finset.univ.image fun p : ZMod 6 × Fin 3 => {sd p.1 (p.2 + 3), sd (p.1 + (p.2 : ℕ) + 2) (5 - p.2)}

/-- two diagonals do not cross: a side of the one is contained in a side of the other -/
def NC (d d' : Finset (Finset (ZMod 6))) : Prop := ∃ P ∈ d, ∃ P' ∈ d', P ⊆ P'

/-- `X` is the set of the corners of a polygon of the dissection `𝒟`: a maximal set of corners that no diagonal of `𝒟` separates -/
def Poly (𝒟 : Finset (Finset (Finset (ZMod 6)))) (X : Finset (ZMod 6)) : Prop :=
  (∀ d ∈ 𝒟, ∃ P ∈ d, X ⊆ P) ∧ ∀ Y, X ⊆ Y → (∀ d ∈ 𝒟, ∃ P ∈ d, Y ⊆ P) → Y = X

/-- a set `𝒟` of diagonals that do not cross, and a map `f` from the labels to the polygons of `𝒟` such that each polygon with `k + 2` corners gets `k` labels -/
def LDis (𝒟 : Finset (Finset (Finset (ZMod 6)))) (f : Fin 4 → Finset (ZMod 6)) : Prop :=
  𝒟 ⊆ Dgs ∧ (∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, NC d d') ∧ (∀ c, Poly 𝒟 (f c)) ∧ ∀ X, Poly 𝒟 X → X.card = (Finset.univ.filter fun c => f c = X).card + 2

/-- the labelled diagonals of a labelled dissection: each side of a diagonal gets the labels of all polygons on this side -/
def ldd (𝒟 : Finset (Finset (Finset (ZMod 6)))) (f : Fin 4 → Finset (ZMod 6)) : Finset (Finset (Finset (ZMod 6) × Finset (Fin 4))) :=
  𝒟.image fun d => d.image fun P => (P, Finset.univ.filter fun c => f c ⊆ P)

/-- a map `σ` of the corners and a permutation `w` of the labels act on the labelled diagonals -/
def mv (σ : ZMod 6 → ZMod 6) (w : Equiv.Perm (Fin 4)) (D : Finset (Finset (ZMod 6) × Finset (Fin 4))) : Finset (Finset (ZMod 6) × Finset (Fin 4)) :=
  D.image fun p => (p.1.image σ, p.2.image w)

/-- the faces of `CPF(W)` are the labelled dissections of the hexagon.** There is a map `D` from the vertices to the labelled diagonals with: `D[(t, i); e_A]` is the diagonal of the text,
for each lift `(t, i)`; each vertex is a class `[x; e_A]` with `0 ≤ t ≤ 5`, and each class is a vertex; `D` is a bijection onto the labelled diagonals; the images of the faces are the sets of the labelled
diagonals of the labelled dissections, and a labelled dissection is determined by them; and `R ∘ w`, `S_1 ∘ w`, `S_2 ∘ w` act on the corners by `k ↦ k + 1`, `1 - k`, `-k` and on the labels by `w`.

Source. Example 13.6 of the paper on the doubled cluster fan, the model by labelled diagonals of a hexagon.

Hand proof. A label is given by a place and a point, and the model gives it a diagonal of the hexagon with a set A of
letters at one end. Another lift of the same label is reached by the shift (t, i) to (t + 6, 4 - i), which turns the
diagonal around and changes the sign of the point; since e_(A^c) = -e_A, the labelled diagonal does not change. The
map from the 42 vertices to labelled diagonals is one to one, and a set of vertices is a face exactly when the
labelled diagonals are those of one labelled dissection; both are finite tests over the coded list of the 42 vertices
and the 631 faces, made by exact evaluation in the kernel of Lean. A labelled dissection is determined by its labelled
diagonals. The maps R, S_1 and S_2 become the turn k -> k+1 and the reflections k -> 1-k and k -> -k of the vertices
of the hexagon, and w acts on the letters; this is checked on the generators.

Fidelity. Same claims, with letters and nodes numbered from 0. The proof is a finite check, not a general argument.
-/
def MODEL : Prop :=
  ∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : Bicolouring cs), IsA3 cs χ →
    ∃ D : FussVtx (Fin 3) → Finset (Finset (ZMod 6) × Finset (Fin 4)),
      (∀ x : ℤ × Fin 3, IsPl χ x → ∀ A : Finset (Fin 4), A.card = (x.2 : ℕ) + 1 → (∃ v, IsCl χ v x A) ∧ ∀ v, IsCl χ v x A → D v = ldg x A) ∧
      (∀ v ∈ verts (cpfL cs χ 1), ∃ (x : ℤ × Fin 3) (A : Finset (Fin 4)), IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ 5 ∧ A.card = (x.2 : ℕ) + 1 ∧ IsCl χ v x A) ∧
      Set.BijOn D (verts (cpfL cs χ 1)) {L | ∃ (x : ℤ × Fin 3) (A : Finset (Fin 4)), IsPl χ x ∧ A.card = (x.2 : ℕ) + 1 ∧ L = ldg x A} ∧
      (∀ F, (∃ f ∈ cpfL cs χ 1, F = f.image D) ↔ ∃ 𝒟 f, LDis 𝒟 f ∧ F = ldd 𝒟 f) ∧
      (∀ 𝒟 f 𝒟' f', LDis 𝒟 f → LDis 𝒟' f' → ldd 𝒟 f = ldd 𝒟' f' → 𝒟 = 𝒟' ∧ f = f') ∧
      ∀ v ∈ verts (cpfL cs χ 1), ∀ w : Equiv.Perm (Fin 4),
        D (thP χ 1 (1, w) v) = mv (fun k => k + 1) w (D v) ∧ D (S12 χ 1 false (fuAct cs w v)) = mv (fun k => 1 - k) w (D v) ∧
          D (S12 χ 1 true (fuAct cs w v)) = mv (fun k => -k) w (D v)

/-- the rotations of a set of diagonals -/
def rots (𝒟 : Finset (Finset (Finset (ZMod 6)))) : Finset (Finset (Finset (Finset (ZMod 6)))) :=
  Finset.univ.image fun r : ZMod 6 => 𝒟.image fun d => d.image fun P => P.image fun k => k + r

/-- The four sets of places of the text are clusters. There are 21 pairs of compatible places in the window, and 14 clusters, each with 3 places in the window `0, …, 5`, and
14 triangulations. The triangulations of the four clusters represent the classes under rotation, with `3`, `3`, `6` and `2` elements. For the first cluster `C` the face `[C, 1]_0` gives the
labels `1, 2, 3, 4` to the triangles `012`, `025`, `235`, `345`.

Source. Example 13.6 of the paper on the doubled cluster fan, the clusters as triangulations.

Hand proof. The nine places at times 0 to 5 correspond one to one to the nine diagonals of the hexagon. Two places are
compatible if and only if the diagonals do not cross; this is a test on the pairs of nine places. There are 21
compatible pairs and 14 compatible triples, and each compatible set extends to a triple. So the clusters are the 14
triangulations. The turn of the hexagon has four orbits on them, of sizes 3, 3, 6 and 2, with the listed
representatives. For the first cluster the four triangles are {0,1,2}, {0,2,5}, {2,3,5} and {3,4,5}, read from the
list.

Fidelity. Same claims with nodes numbered from 0. The proof is a finite check by exact evaluation.
-/
def CLUSTERS : Prop :=
  Dgs.card = 9 ∧
  (∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : Bicolouring cs), IsA3 cs χ →
    Set.BijOn dg {x | IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ 5} Dgs ∧
    Cmp χ 1 0 {(0, 1), (1, 0), (1, 2)} ∧ Cmp χ 1 0 {(1, 0), (1, 2), (2, 1)} ∧ Cmp χ 1 0 {(1, 0), (2, 1), (3, 2)} ∧ Cmp χ 1 0 {(1, 0), (3, 2), (5, 0)} ∧
    {C | Cmp χ 1 0 C ∧ C.card = 2}.ncard = 21 ∧ {C | Cmp χ 1 0 C ∧ C.card = 3}.ncard = 14 ∧ (∀ C, Cmp χ 1 0 C → ∃ C', C ⊆ C' ∧ Cmp χ 1 0 C' ∧ C'.card = 3) ∧ ∀ C, Cmp χ 1 0 C → C.card ≤ 3) ∧
  (∃ T : Finset (Finset (Finset (Finset (ZMod 6)))), (∀ 𝒟, 𝒟 ∈ T ↔ 𝒟 ⊆ Dgs ∧ (∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, NC d d') ∧ 𝒟.card = 3) ∧ T.card = 14 ∧
    T = rots {dg (0, 1), dg (1, 0), dg (1, 2)} ∪ rots {dg (1, 0), dg (1, 2), dg (2, 1)} ∪ rots {dg (1, 0), dg (2, 1), dg (3, 2)} ∪ rots {dg (1, 0), dg (3, 2), dg (5, 0)}) ∧
  (rots {dg (0, 1), dg (1, 0), dg (1, 2)}).card = 3 ∧ (rots {dg (1, 0), dg (1, 2), dg (2, 1)}).card = 3 ∧ (rots {dg (1, 0), dg (2, 1), dg (3, 2)}).card = 6 ∧
    (rots {dg (1, 0), dg (3, 2), dg (5, 0)}).card = 2 ∧
  LDis {dg (0, 1), dg (1, 0), dg (1, 2)} ![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] ∧
  ldd {dg (0, 1), dg (1, 0), dg (1, 2)} ![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] = {ldg (0, 1) {0, 1}, ldg (1, 0) {0}, ldg (1, 2) {0, 1, 2}}

/-! ### The numbers of an element `w` and the tables -/

/-- `ℓ_1`: the number of the labels that `w` fixes -/
def n1 (w : Equiv.Perm (Fin 4)) : ℕ := (Finset.univ.filter fun z => w z = z).card
/-- `ℓ_2`: the number of the labels in the 2-cycles of `w` -/
def n2 (w : Equiv.Perm (Fin 4)) : ℕ := (Finset.univ.filter fun z => w z ≠ z ∧ w (w z) = z).card
/-- `p`: the number of the sets `A` of two labels with `wA = A` -/
def np2 (w : Equiv.Perm (Fin 4)) : ℕ := (Finset.univ.filter fun A : Finset (Fin 4) => A.card = 2 ∧ A.image w = A).card
/-- `q`: the number of the sets `A` of two labels with `wA = A^c` -/
def nq2 (w : Equiv.Perm (Fin 4)) : ℕ := (Finset.univ.filter fun A : Finset (Fin 4) => A.card = 2 ∧ A.image w = Aᶜ).card

/-- an entry of the tables: the value for the class of `1`, `(12)`, `(12)(34)`, `(123)`, `(1234)`; the class is read off from `(ℓ_1, ℓ_2)` -/
def tb {α : Type} (a b c d e : α) (w : Equiv.Perm (Fin 4)) : α :=
  if n1 w = 4 then a else if n1 w = 2 then b else if n2 w = 4 then c else if n1 w = 1 then d else e

/-- the face numbers: `K` has `a` vertices, `b` edges, `c` triangles, the empty face, and no other faces -/
def HasF {V : Type} (K : Finset (Finset V)) (F : ℕ × ℕ × ℕ) : Prop :=
  ∅ ∈ K ∧ (K.filter fun A => A.card = 1).card = F.1 ∧ (K.filter fun A => A.card = 2).card = F.2.1 ∧ (K.filter fun A => A.card = 3).card = F.2.2 ∧ ∀ A ∈ K, A.card ≤ 3

/-- `K_ν`, the orbit complex of `S_ν ∘ w`; `b = false` for `ν = 1`, `b = true` for `ν = 2` -/
noncomputable def KS {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} (χ : Bicolouring cs) (b : Bool) (w : Equiv.Perm (Fin 4)) : Finset (Finset (AtomOf (FussVtx (Fin 3)))) :=
  orbitS (cpfL cs χ 1) {fun v => S12 χ 1 b (fuAct cs w v)}

/-- the orbit complex of `R^j ∘ w`, `j ∈ ℤ`, `R` the rotation of the print -/
noncomputable def KR {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} (χ : Bicolouring cs) (j : ℤ) (w : Equiv.Perm (Fin 4)) : Finset (Finset (AtomOf (FussVtx (Fin 3)))) :=
  orbitS (cpfL cs χ 1) {thP χ 1 (j, w)}

/-- two elements are conjugate if and only if they have the same `(ℓ_1, ℓ_2)`; each `w` has the numbers of one of the five.

Source. Example 13.6 of the paper on the doubled cluster fan, the conjugacy classes.

Hand proof. The 24 permutations of four letters are listed. For each w four numbers are computed: the number of fixed
letters, the number of letters in 2-cycles, the number of two-letter sets A with wA = A, and the number of those with
wA = A^c. They take the five printed values, and two permutations are conjugate exactly when the first two numbers
agree. The kernel of Lean evaluates all cases.

Fidelity. The statement is over all 24 permutations and not only over the five class representatives.
-/
def CLASSES : Prop :=
  (∀ w : Equiv.Perm (Fin 4), (n1 w, n2 w, np2 w, nq2 w) = tb (4, 0, 6, 0) (2, 2, 2, 0) (0, 4, 2, 4) (1, 0, 0, 0) (0, 0, 0, 2) w) ∧
  (∀ w w' : Equiv.Perm (Fin 4), IsConj w w' ↔ n1 w = n1 w' ∧ n2 w = n2 w') ∧
  (n1 1, n2 1) = (4, 0) ∧ (n1 (Equiv.swap 0 1), n2 (Equiv.swap 0 1)) = (2, 2) ∧ (n1 (Equiv.swap 0 1 * Equiv.swap 2 3), n2 (Equiv.swap 0 1 * Equiv.swap 2 3)) = (0, 4) ∧
  (n1 (Equiv.swap 0 1 * Equiv.swap 1 2), n2 (Equiv.swap 0 1 * Equiv.swap 1 2)) = (1, 0) ∧
  (n1 (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3), n2 (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3)) = (0, 0)

/-- the diagonal of the hexagon with the ends `a` and `b`, given by its two sides -/
def dE (a b : ZMod 6) : Finset (Finset (ZMod 6)) := {sd a ((b - a).val + 1), sd b ((a - b).val + 1)}

/-- the five orbits of diagonals of `K_2`, in the cyclic order of the print: `{1,5}`; `{2,4}`; `{0,2} {0,4}`; `{0,3}`; `{1,3} {3,5}` -/
def O5 : Fin 5 → Finset (Finset (Finset (ZMod 6))) := ![{dE 1 5}, {dE 2 4}, {dE 0 2, dE 0 4}, {dE 0 3}, {dE 1 3, dE 3 5}]

/-- the diagonals (without labels) of all vertices of `CPF(W)` in the members of a set `F` of orbits: the diagonal of a vertex `[x; e_A]` is `dg x` -/
def dgF {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} (χ : Bicolouring cs) (F : Finset (AtomOf (FussVtx (Fin 3)))) : Set (Finset (Finset (ZMod 6))) :=
  {d | ∃ o ∈ F, ∃ v ∈ o.val, ∃ (x : ℤ × Fin 3) (A : Finset (Fin 4)), IsPl χ x ∧ A.card = (x.2 : ℕ) + 1 ∧ IsCl χ v x A ∧ d = dg x}

/-- The five orbits of diagonals form a cycle in which exactly the neighbours do not cross. Each edge of
`K_2` consists of labelled diagonals of two neighbour orbits. The numbers of the edges for the pairs (first, second), (second, third), (third, fourth), (fourth, fifth), (fifth, first) are
`ℓ_1(ℓ_1 - 1)`, `ℓ_1ℓ_2`, `2q`, `2q`, `ℓ_1ℓ_2`, where `2q` stands only if `w` is conjugate to `(12)(34)`, and is `0` if not. -/
def EDGES {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} (χ : Bicolouring cs) (w : Equiv.Perm (Fin 4)) : Prop :=
  (∀ a b : Fin 5, a ≠ b → ((∀ d ∈ O5 a, ∀ d' ∈ O5 b, NC d d') ↔ b = a + 1 ∨ a = b + 1)) ∧
  (∀ F ∈ KS χ true w, F.card = 2 → ∃ a : Fin 5, dgF χ F = ↑(O5 a ∪ O5 (a + 1))) ∧
  ∀ a : Fin 5, {F | F ∈ KS χ true w ∧ F.card = 2 ∧ dgF χ F = ↑(O5 a ∪ O5 (a + 1))}.ncard =
    ![n1 w * (n1 w - 1), n1 w * n2 w, if n2 w = 4 then 2 * nq2 w else 0, if n2 w = 4 then 2 * nq2 w else 0, n1 w * n2 w] a

/-- the formulas of the text and the rows of the table.
`K_1`: `p + ℓ_2` points. `K_2`: `2ℓ_1 + q + 2ℓ_2` vertices and `ℓ_1(ℓ_1 - 1) + 2ℓ_1ℓ_2` edges, and `4q` more edges if `w` is conjugate to `(12)(34)`; `j = 0`: `6ℓ_1 + 3p` vertices.
`j = 3`: `3q + 3ℓ_2` vertices. The case `(j, w) = (0, 1)` is `CPF(W)` itself: 42 vertices, 252 edges, 336 triangles.

Source. Example 13.6 of the paper on the doubled cluster fan, the table of face numbers.

Hand proof. For each exponent j and each w the faces that R^j o w keeps are found in the coded list of 631 faces. An
invariant face with k orbits of vertices is a face with k vertices of the orbit complex. The counts for k = 1, 2, 3
are computed and compared with the printed formulas in the numbers of fixed letters and of cycles of w. The number of
edges between two neighbouring kinds of vertices is counted in the same way. The kernel of Lean evaluates all cases.
The passage from the coded list to CPF(W) is the statement BRIDGE together with the proof that the code is a bijection
that respects faces and maps.

Fidelity. Same numbers, for all w and all exponents modulo 6. The proof is a finite check.
-/
def FACENUMBERS : Prop :=
  ∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : Bicolouring cs), IsA3 cs χ → ∀ w : Equiv.Perm (Fin 4),
    HasF (cpfL cs χ 1) (42, 252, 336) ∧
    HasF (KS χ false w) (np2 w + n2 w, 0, 0) ∧ HasF (KS χ false w) (tb (6, 0, 0) (4, 0, 0) (6, 0, 0) (0, 0, 0) (0, 0, 0) w) ∧
    HasF (KS χ true w) (2 * n1 w + nq2 w + 2 * n2 w, n1 w * (n1 w - 1) + 2 * n1 w * n2 w + (if n2 w = 4 then 4 * nq2 w else 0), 0) ∧
    HasF (KS χ true w) (tb (8, 12, 0) (8, 10, 0) (12, 16, 0) (2, 0, 0) (2, 0, 0) w) ∧ EDGES χ w ∧
    ∀ j : ℤ,
      (j % 6 = 0 → HasF (KR χ j w) (tb (42, 252, 336) (18, 42, 0) (6, 0, 0) (6, 0, 0) (0, 0, 0) w) ∧ (KR χ j w).card = 1 + 6 * n1 w + 3 * np2 w + tb (252 + 336) 42 0 0 0 w) ∧
      (j % 6 = 3 → HasF (KR χ j w) (tb (0, 0, 0) (6, 0, 0) (24, 48, 0) (0, 0, 0) (6, 0, 0) w) ∧ (KR χ j w).card = 1 + 3 * nq2 w + 3 * n2 w + tb 0 0 48 0 0 w) ∧
      (j % 6 = 2 ∨ j % 6 = 4 → HasF (KR χ j w) (tb (0, 0, 0) (0, 0, 0) (0, 0, 0) (6, 0, 0) (0, 0, 0) w)) ∧
      (j % 6 = 1 ∨ j % 6 = 5 → KR χ j w = {∅})

/-- `s` is the complex dimension of the `z` with `w z = exp(-2πi j/6) z`;

Source. Example 13.6 of the paper on the doubled cluster fan, the dimensions in the table.

Hand proof. By the count of invariant faces, chi~ of the orbit complex of R^j o w is -(-5)^s, where s is the dimension
of the eigenspace and 5 = h + 1. The alternating sum of the face numbers gives chi~ as a number. Different powers of
-5 are different, so s is determined. For the reflections the dimension of ker(w^2 - 1) is the dimension of the fixed
space of w^2, which is read from the list of cycle types.

Fidelity. Same values for all w. The proof gets s from the Euler characteristic and not from the eigenvalues of w.
-/
def DIMENSIONS : Prop :=
  ∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : Bicolouring cs), IsA3 cs χ → ∀ w : Equiv.Perm (Fin 4),
    Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w ^ 2 - 1)) = tb 3 3 3 1 1 w ∧
    ∀ j : ℤ, LCTRE.rchi (KR χ j w) = -(-5) ^ Module.finrank ℂ (LinearMap.ker (AP cs χ 1 (j, w) - 1)) ∧
      Module.finrank ℂ (LinearMap.ker (AP cs χ 1 (j, w) - 1)) =
        if j % 6 = 0 then tb 3 2 1 1 0 w else if j % 6 = 3 then tb 0 1 2 0 1 w else if j % 6 = 2 ∨ j % 6 = 4 then tb 0 0 0 1 0 w else 0

/-! ### The cube -/

/-- the half vectors `u_i = ½ e_{1, i+1}`, `i = 1, 2, 3` -/
noncomputable def uv (i : Fin 3) : Fin 3 →₀ ℝ := (1 / 2 : ℝ) • eA {0, i.succ}
/-- the sign of the corner `e_A`, `|A| ∈ {1, 3}`, at `u_i` -/
def sg (A : Finset (Fin 4)) (i : Fin 3) : ℤ := if A.card < 2 * (A ∩ {0, i.succ}).card then 1 else -1
/-- `A` stands for a corner -/
def Cor (A : Finset (Fin 4)) : Prop := A.card = 1 ∨ A.card = 3

/-- The points `e_A`, `|A| ∈ {1, 3}`, are the eight points `±u_1 ± u_2 ± u_3`, each once, so they are the corners of a cube; the points
`½ e_A`, `|A| = 2`, are the six points `±u_i`, the midpoints of its faces. For `w = 1`: the vertices of `K_1` are the points `e_A`, `|A| = 2` (real vectors `ρ_1`), and `K_1` has no edges; the vertices of
`K_2` are the points `e_A`, `|A| ∈ {1, 3}` (real vectors `ρ_2`), and two of them form an edge if and only if the corners differ in exactly one sign, that is, if they form an edge of the cube; `K_2` has no
other faces.

Source. Example 13.6 of the paper on the doubled cluster fan, the description of the orbit complex by the cube.

Hand proof. In coordinates the form is one half of the sum of the products of the coordinates. Let u_i be one half of
e_A for the set A that consists of the first letter and the letter i + 1. The three vectors u_i are orthogonal of
equal length: <u_i, u_j> is 1/8 for i = j and 0 otherwise. For a set A of two letters, one half of e_A is u_i or -u_i
for some i. For a set A of one or three letters, e_A is a sum of u_1, u_2, u_3 with signs, and each choice of signs
occurs exactly once. So the eight points e_A of the second kind are the corners of a cube, and the six points of the
first kind are the centres of its faces. For w = 1 the lists of the faces that S_1 and S_2 keep are computed. The
first list has the six points of the first kind and no edges. The second has the eight corners, and two of them form
an edge exactly when they differ in one sign.

Fidelity. The formal form is one half of that of the paper, so the squared lengths carry this factor. The lists are
finite checks by exact evaluation.
-/
def CUBE : Prop :=
  ∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : Bicolouring cs), IsA3 cs χ →
    (∀ i j, F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (uv i) (uv j) = if i = j then 1 / 8 else 0) ∧
    (∀ A, Cor A → eA A = ∑ i, (sg A i : ℝ) • uv i) ∧ Set.BijOn sg {A | Cor A} {ε | ∀ i, ε i = 1 ∨ ε i = -1} ∧
    (∀ A : Finset (Fin 4), A.card = 2 → ∃ i, (1 / 2 : ℝ) • eA A = uv i ∨ (1 / 2 : ℝ) • eA A = -uv i) ∧
    (∀ i, ∃ A A' : Finset (Fin 4), A.card = 2 ∧ A'.card = 2 ∧ uv i = (1 / 2 : ℝ) • eA A ∧ -uv i = (1 / 2 : ℝ) • eA A') ∧
    (∃ v : Finset (Fin 4) → FussVtx (Fin 3), (∀ A, A.card = 2 → v A ∈ verts (cpfL cs χ 1) ∧ ray χ 1 false (v A) = (eA A, 0)) ∧
      ∀ F, F ∈ KS χ false 1 ↔ F = ∅ ∨ ∃ A, A.card = 2 ∧ F = {⟨{v A}⟩}) ∧
    ∃ v : Finset (Fin 4) → FussVtx (Fin 3), (∀ A, Cor A → v A ∈ verts (cpfL cs χ 1) ∧ ray χ 1 true (v A) = (eA A, 0)) ∧
      ∀ F, F ∈ KS χ true 1 ↔ F = ∅ ∨ (∃ A, Cor A ∧ F = {⟨{v A}⟩}) ∨
        ∃ A A', Cor A ∧ Cor A' ∧ (Finset.univ.filter fun i => sg A i ≠ sg A' i).card = 1 ∧ F = {⟨{v A}⟩, ⟨{v A'}⟩}

/-- (a, y) ↦ (a, 1, y)`; -/
def BRIDGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ χ : Bicolouring cs,
    Function.Injective (N3Mixed.jv (B := B)) ∧ (cpf cs χ).image (fun s => s.image N3Mixed.jv) = cpfL cs χ 1 ∧
    ∀ v ∈ verts (cpf cs χ), ∀ (j : ℕ) (w : W), thP χ 1 ((j : ℤ), w) (N3Mixed.jv v) = N3Mixed.jv (rowT χ (j, w) v)

/-- Source. Example 13.6 of the paper on the doubled cluster fan. It is the conjunction of BRIDGE, VECTORS, MODEL,
CLUSTERS, CLASSES, FACENUMBERS, DIMENSIONS and CUBE.

Hand proof. The unit only assembles these parts; each proof is with its statement above. BRIDGE: for m = 1 the Fuss
complex CPF^(1)(W) is CPF(W), because the only colour is 1 and the two compatibility conditions then agree. All other
parts use one coded list: each vertex gets a number that encodes its place and its set of letters, a face is a set of
codes with pairwise zero products and points from one facet [C, g]_0, and it is proved that the coded faces are the
faces of CPF(W) and that R, S_1, S_2 and w act on the codes as they act on the vertices. After that each claim is a
finite test, evaluated exactly in the kernel of Lean.

Fidelity. Nodes and letters are numbered from 0, and the form is one half of that of the paper. The ranks 5^s of the
homology in the table come from the Main Theorem, which is another theorem; this unit gives s, the Euler
characteristics and the face numbers.
-/
def UNIT_EXA3 : Prop := BRIDGE ∧ VECTORS ∧ MODEL ∧ CLUSTERS ∧ CLASSES ∧ FACENUMBERS ∧ DIMENSIONS ∧ CUBE

end EXA3

/-! ## Part 0: the level-one model and the complex `CPF(W)` of the library, for every `W` -/

namespace EXA3

open Finset F1 F16 F48 RT Conj86 N3Mixed
open FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL
open F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux
open scoped Classical
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite fG
attribute [local instance] FUSS.FussVtx.linearOrder F16.CPFVtx.linearOrder

section Br

variable (Q : F18.CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)
variable (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order)

include hχ hL h2 in
/-- each root of the level `t` is the root of a place at the time `t` -/
theorem lev_dd : ∀ (t : ℕ), t ≤ χ.order + 1 → ∀ a ∈ lev χ t, ∃ i : Q.B, PlQ Q (t, i) ∧ N3Mixed.dd Q (t, i) = a
  | 0, _, a, h => by
    obtain ⟨i, hi, rfl⟩ := (Levels.mem_lev_zero_iff χ a).mp h
    have h1 : PlQ Q ((0 : ℤ), i) := (Pl_col Q hχ _).2 (by simpa using hi)
    exact ⟨i, by simpa using h1, by rw [Nat.cast_zero, dd_zero Q h1]⟩
  | 1, _, a, h => by
    obtain ⟨i, hi, rfl⟩ := (Levels.mem_lev_one_iff χ a).mp h
    have h1 : PlQ Q ((1 : ℤ), i) := (Pl_col Q hχ _).2 (by simpa using hi)
    exact ⟨i, by simpa using h1, by rw [Nat.cast_one, dd_one Q]⟩
  | t + 2, ht, a, h => by
    obtain ⟨b, hb, rfl⟩ := (Levels.mem_lev_add_two_iff Q.cs χ hL (by omega) a).mp h
    obtain ⟨i, h1, rfl⟩ := lev_dd t (by omega) b hb
    refine ⟨i, by push_cast; exact (Pl_step Q t i).2 h1, ?_⟩
    push_cast
    exact dd_step Q hχ (t, i)

include hχ hL h2 in
/-- each face of `CPF(W)` is a face of the level-one model -/
theorem face_one {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs χ) : ∃ f ∈ cpfL Q.cs χ 1, ∀ y, y ∈ f ↔ ∃ v ∈ s, jv v = y := by
  set p := pm Q hχ (m := 1) le_rfl hL h2 with hp
  obtain ⟨A, hA, g, hsm⟩ : ∃ A ∈ gammaC χ, ∃ g : Q.G, ∀ v, v ∈ s ↔ ∃ a ∈ A, v = ⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs g (xv χ a)⟩ := by
    unfold cpf at hs
    obtain ⟨⟨A, g⟩, hAg, rfl⟩ := Finset.mem_image.1 hs
    refine ⟨A, (Finset.mem_product.1 hAg).1, g, fun v => ?_⟩
    rw [Finset.mem_image]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩
  obtain ⟨g1, g2, g3⟩ := (gamma_iff' Q.irr hL).1 hA
  -- the places of the labels
  have hx : ∀ a : Q.B →₀ ℝ, ∃ x : ℤ × Q.B, a ∈ A → PlQ Q x ∧ 0 ≤ x.1 ∧ x.1 < ((1 : ℕ) : ℤ) * χ.order + 2 ∧ N3Mixed.dd Q x = a ∧ a ∈ lev χ x.1.toNat := by
    intro a
    by_cases h : a ∈ A
    · obtain ⟨t, h3, h4⟩ := Levels.exists_mem_lev Q.cs χ hL (g1 h)
      obtain ⟨i, h5, h6⟩ := lev_dd Q hχ hL h2 t h3 a h4
      exact ⟨((t : ℤ), i), fun _ => ⟨h5, by dsimp only; omega, by push_cast; omega, h6, by simpa using h4⟩⟩
    · obtain ⟨i⟩ := Q.irr.1
      exact ⟨(0, i), fun h' => absurd h' h⟩
  choose π hπ using hx
  let C : Finset (ℤ × Q.B) := A.image π
  have hCw : p.Win C := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨(hπ a ha).1, (hπ a ha).2.1, (hπ a ha).2.2.1⟩
  have hinj : Set.InjOn π A := fun a ha b hb h => by rw [← (hπ a ha).2.2.2.1, h, (hπ b hb).2.2.2.1]
  have hFL : ∀ i : ℕ, i < 1 * χ.order + 2 → FL χ A i = p.FP C i := by
    intro i hi
    ext r
    rw [mem_Fl, PM.mem_FP]
    constructor
    · rintro ⟨a, ha, h1, rfl⟩
      obtain ⟨b1, b2, b3, b4, b5⟩ := hπ a ha
      have h3 : (π a).1.toNat ≤ χ.order + 1 := by push_cast at b3; omega
      have h4 := Levels.lev_unique Q.cs χ hL h3 (by omega) b5 h1
      exact ⟨π a, Finset.mem_image_of_mem _ ha, by omega, congrArg (F16.rootRefl Q.cs) b4⟩
    · rintro ⟨x, hx, h1, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b1, b2, b3, b4, b5⟩ := hπ a ha
      refine ⟨a, ha, ?_, (congrArg (F16.rootRefl Q.cs) b4).symm⟩
      rw [show (π a).1.toNat = i by omega] at b5; exact b5
  have hc : p.Cm C := by
    refine (PM.cm_iff (p := p) hL h2 hCw).2 ?_
    have e : PP (fun i => RT.pi (FL χ A i)) (χ.order + 2) = p.q C := by
      unfold PM.q; rw [one_mul]; exact PP_congr fun i hi => by rw [hFL i (by omega)]
    rw [← e, Finset.card_image_of_injOn hinj]
    exact ⟨g2, g3⟩
  refine ⟨C.image fun x => p.V x (F16.CoxeterSystem.geometricRepresentation Q.cs g (p.ll x)), (p.faces _).2 ⟨C, g, hCw, hc, by congr!⟩, fun y => ?_⟩
  have hv1 : ∀ a ∈ A, p.V (π a) (F16.CoxeterSystem.geometricRepresentation Q.cs g (p.ll (π a))) = jv ⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs g (xv χ a)⟩ := by
    intro a ha
    obtain ⟨b1, b2, b3, b4, b5⟩ := hπ a ha
    refine (V_one Q hχ b1 b2 b3 g).trans ?_
    have h5 : xv χ (N3Mixed.dd Q (π a)) = N3Mixed.ll Q (π a) := p.xv_d _ b1
    rw [b4] at h5
    rw [b4, h5]
    rfl
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, (hsm _).2 ⟨a, ha, rfl⟩, (hv1 a ha).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (hsm _).1 hv
    exact ⟨π a, Finset.mem_image_of_mem _ ha, hv1 a ha⟩

end Br

end EXA3

namespace EXA3

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM F74

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder F16.CPFVtx.linearOrder

theorem prove_bridge : BRIDGE := by
  intro B W _ _ M _ _ cs hI χ
  let Q := QQ cs hI χ
  have hL := F44.OptApi.levelsL1_at cs hI χ
  have h2 : 2 ≤ χ.order := F59.Orb.order_ge_two (F18.CoxFactor.mk B M W cs χ hI)
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hI χ
  have hset : (cpf cs χ).image (fun s => s.image N3Mixed.jv) = cpfL cs χ 1 := by
    ext f
    rw [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨f, hf, h⟩ := face_one Q (χ := χ) rfl hL h2 hs
      have : s.image N3Mixed.jv = f := by ext y; rw [h y, Finset.mem_image]
      rw [this]; exact hf
    · intro hf
      obtain ⟨s, hs, h, -⟩ := N3Mixed.one_face Q (χ := χ) rfl hL h2 hk hf
      exact ⟨s, hs, by ext y; rw [h y, Finset.mem_image]⟩
  have hcx : IsComplex (cpf cs χ) := F16.cpf_isComplex cs χ
  have hcx1 : IsComplex (cpfL cs χ 1) := cpf_cx Q (χ := χ) rfl le_rfl
  have hray : ∀ v ∈ verts (cpf cs χ), N3Mixed.jv v ∈ verts (cpfL cs χ 1) ∧ ray χ 1 false (N3Mixed.jv v) = xiRay χ k ⟨false, v⟩ := by
    intro v hv
    have h1 : ({N3Mixed.jv v} : Finset (FussVtx B)) ∈ cpfL cs χ 1 := by
      rw [← hset]; exact Finset.mem_image.2 ⟨{v}, (ROTHOM.mem_verts_iff hcx).1 hv, Finset.image_singleton _ _⟩
    refine ⟨(ROTHOM.mem_verts_iff hcx1).2 h1, ?_⟩
    obtain ⟨s, hs, h, h5⟩ := N3Mixed.one_face Q (χ := χ) rfl hL h2 hk h1
    obtain ⟨v', hv', h6⟩ := (h _).1 (Finset.mem_singleton_self _)
    rw [← N3Mixed.jv_inj h6]; exact h5 v' hv'
  refine ⟨N3Mixed.jv_inj, hset, fun v hv j w => ?_⟩
  obtain ⟨a1, a2⟩ := hray v hv
  obtain ⟨b1, b2⟩ := ROTCM.ray_row cs χ k hk false (j, w) hv
  obtain ⟨c1, c2⟩ := hray _ b2
  have hm := (prove_maps B W M cs hI χ 1 le_rfl).2 _ a1
  have e1 : thP χ 1 ((j : ℤ), w) (N3Mixed.jv v) ∈ verts (cpfL cs χ 1) := (hm.2.1 (0, 1) ((j : ℤ), w)).1
  have e2 := congrArg (ROTHOM.thE B) (hm.2.2.2.2 ((j : ℤ), w))
  rw [AP_thE] at e2
  unfold rho1 at e2
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at e2
  have e3 : ray χ 1 false (thP χ 1 ((j : ℤ), w) (N3Mixed.jv v)) = ray χ 1 false (N3Mixed.jv (rowT χ (j, w) v)) := by
    rw [e2, c2, b1, a2]
    unfold rowL an wL
    rw [LinearMap.comp_apply]
    push_cast
    rw [one_mul]
  have U := FUSSRAY.unitProof_FUSSRAY B W M cs hI χ 1 le_rfl
  exact ((U.2.1 _ e1 false).2 _ c1 false 1 one_pos (by rw [one_smul, e3])).2

end EXA3

namespace EXA3

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "σr" => F16.CoxeterSystem.geometricRepresentation
local notation "S4" => Equiv.Perm (Fin 4)

/-! ### Coordinates -/

theorem crd_E (v : Fin 3 →₀ ℝ) : P4TR.E v = crd v := by
  funext z
  unfold P4TR.E crd
  rw [DICTA.coords_apply, Fin.sum_univ_three]
  fin_cases z <;> simp [Fin.ext_iff] <;> ring

theorem card_ind (A : Finset (Fin 4)) : (A.card : ℝ) = (if (0 : Fin 4) ∈ A then 1 else 0) + (if (1 : Fin 4) ∈ A then 1 else 0) + (if (2 : Fin 4) ∈ A then 1 else 0) +
    (if (3 : Fin 4) ∈ A then 1 else 0) := by
  have h : (A.card : ℝ) = ∑ z : Fin 4, if z ∈ A then (1 : ℝ) else 0 := by rw [Finset.sum_boole]; simp
  rw [h, Fin.sum_univ_four]

theorem crd_eA (A : Finset (Fin 4)) (z : Fin 4) : crd (eA A) z = (if z ∈ A then 1 else 0) - (A.card : ℝ) / 4 := by
  have e : ∀ i : Fin 3, eA A i = ∑ z : Fin 4, if z ≤ i.castSucc then ((if z ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / 4) else 0 := fun i => rfl
  unfold crd
  rw [Fin.sum_univ_three, e, e, e]
  simp only [Fin.sum_univ_four]
  rw [card_ind]
  fin_cases z <;> simp [Fin.ext_iff, Fin.le_def] <;> ring

theorem E_eA (A : Finset (Fin 4)) : P4TR.E (eA A) = P4TR.ind A := by
  funext z
  rw [crd_E, crd_eA]; unfold P4TR.ind; rw [Fintype.card_fin]; push_cast
  by_cases h : z ∈ A <;> simp [h]

theorem eA_inj {A B : Finset (Fin 4)} (hc : A.card = B.card) (h : eA A = eA B) : A = B := by
  have h1 := congrArg P4TR.E h
  rw [E_eA, E_eA] at h1
  exact P4TR.ind_inj hc h1

theorem eA_compl (A : Finset (Fin 4)) : eA Aᶜ = -eA A := by
  apply P4TR.E_inj
  rw [P4TR.E_neg, E_eA, E_eA, ← P4TR.ind_compl (by simp)]
  congr 1
  ext z; simp

section Sys

variable {cs : CoxeterSystem (CoxeterMatrix.A 3) S4} {χ : Bicolouring cs} (h3 : IsA3 cs χ)

include h3

theorem act_eA (u : S4) (A : Finset (Fin 4)) : σr cs u (eA A) = eA (A.image u) := by
  apply P4TR.E_inj
  rw [E_eA, (P4TR.E_act_ind cs h3.1 u (eA A) A).1 (E_eA A)]

theorem irr : F16.IsIrreducible (CoxeterMatrix.A 3) := DICTA.path_irreducible (by norm_num)

theorem ord : χ.order = 4 := DICTA.typeA_order χ (by norm_num)

theorem prod_f : χ.prod false = Equiv.swap 1 2 := by
  have e : (Finset.univ.filter fun i : Fin 3 => χ.colour i = false) = {1} := by
    ext i; rw [Finset.mem_filter, h3.2]; fin_cases i <;> simp
  unfold Bicolouring.prod
  refine (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans ?_
  rw [Finset.noncommProd_singleton, h3.1]
  decide

theorem prod_t : χ.prod true = Equiv.swap 0 1 * Equiv.swap 2 3 := by
  have e : (Finset.univ.filter fun i : Fin 3 => χ.colour i = true) = insert 0 {2} := by
    ext i; rw [Finset.mem_filter, h3.2]; fin_cases i <;> simp
  unfold Bicolouring.prod
  refine (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans ?_
  refine (Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide)).trans ?_
  rw [Finset.noncommProd_singleton, h3.1, h3.1]
  decide

theorem fund (i : Fin 3) : TWM.fundW (CoxeterMatrix.A 3) i = eA (Finset.univ.filter fun z => z ≤ i.castSucc) := by
  set y := TWM.fundW (CoxeterMatrix.A 3) i with hy
  let Q := QQ cs (irr h3) χ
  have h1 : ∀ j : Fin 3, σr cs (cs.simple j) y = y - (if j = i then (1 : ℝ) else 0) • simpleRoot j := by
    intro j
    have h := simple_grp Q j (om Q i)
    rw [bf_om] at h
    have h2 : y = om Q i := fund_eq Q (χ := χ) rfl (m := 1) le_rfl i
    rw [h2]
    refine h.trans ?_
    congr 2
    split_ifs <;> norm_num
  have h2 : ∀ j z, P4TR.E y (Equiv.swap j.castSucc j.succ z) = P4TR.E y z - (if j = i then (1 : ℝ) else 0) * P4TR.E (simpleRoot j) z := by
    intro j z
    have h := congrArg (fun v => P4TR.E v z) (h1 j)
    rw [P4TR.E_act cs h3.1, h3.1, Equiv.swap_inv] at h
    rw [h, crd_E, crd_E, crd_E]
    unfold crd
    simp only [Fin.sum_univ_three, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hs : P4TR.E y 0 + P4TR.E y 1 + P4TR.E y 2 + P4TR.E y 3 = 0 := by
    have h00 : ∀ z : Fin 4, P4TR.E y z = y 0 * ((if z = 0 then 1 else 0) - (if z = 1 then 1 else 0)) + y 1 * ((if z = 1 then 1 else 0) - (if z = 2 then 1 else 0)) +
        y 2 * ((if z = 2 then 1 else 0) - (if z = 3 then 1 else 0)) := fun z => by rw [crd_E]; unfold crd; rw [Fin.sum_univ_three]; rfl
    generalize P4TR.E y = f at h00
    rw [h00, h00, h00, h00]
    norm_num [Fin.ext_iff]
  have r : ∀ (j : Fin 3) (z : Fin 4), P4TR.E (simpleRoot j) z = (if z = j.castSucc then 1 else 0) - (if z = j.succ then 1 else 0) := by
    intro j z
    rw [crd_E]; unfold crd simpleRoot
    rw [Fin.sum_univ_three]
    fin_cases j <;> fin_cases z <;> simp [Fin.ext_iff]
  have a0 := h2 0 0; have a1 := h2 1 1; have a2 := h2 2 2
  rw [r] at a0 a1 a2
  apply P4TR.E_inj
  rw [E_eA]
  funext z
  simp only [show Equiv.swap (Fin.castSucc (0 : Fin 3)) (Fin.succ 0) 0 = 1 by decide, show Equiv.swap (Fin.castSucc (1 : Fin 3)) (Fin.succ 1) 1 = 2 by decide,
    show Equiv.swap (Fin.castSucc (2 : Fin 3)) (Fin.succ 2) 2 = 3 by decide] at a0 a1 a2
  have k : ∀ (C : Finset (Fin 4)) (z : Fin 4) , P4TR.ind C z = (if z ∈ C then 1 else 0) - (C.card : ℝ) / 4 := by
    intro C z; unfold P4TR.ind; rw [Fintype.card_fin]; push_cast; by_cases h : z ∈ C <;> simp [h]
  rw [k]
  generalize P4TR.E y = f at *
  fin_cases i
  · rw [show (Finset.univ.filter fun z : Fin 4 => z ≤ Fin.castSucc ((fun i => i) ⟨0, by norm_num⟩ : Fin 3)) = {0} by decide]
    norm_num [Fin.ext_iff] at a0 a1 a2
    fin_cases z <;> norm_num [Fin.ext_iff] <;> linarith
  · rw [show (Finset.univ.filter fun z : Fin 4 => z ≤ Fin.castSucc ((fun i => i) ⟨1, by norm_num⟩ : Fin 3)) = {0, 1} by decide]
    norm_num [Fin.ext_iff] at a0 a1 a2
    fin_cases z <;> norm_num [Fin.ext_iff] <;> linarith
  · rw [show (Finset.univ.filter fun z : Fin 4 => z ≤ Fin.castSucc ((fun i => i) ⟨2, by norm_num⟩ : Fin 3)) = {0, 1, 2} by decide]
    norm_num [Fin.ext_iff] at a0 a1 a2
    fin_cases z <;> norm_num [Fin.ext_iff] <;> linarith

end Sys

end EXA3

namespace EXA3

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "σr" => F16.CoxeterSystem.geometricRepresentation
local notation "S4" => Equiv.Perm (Fin 4)
local notation "XA" cs:max χ:max => P1OF.cpfL cs χ 1

/-! ### The places in the window `0, …, 5` -/

/-- the nine places at the times `0, …, 5` -/
def pl : Fin 9 → ℤ × Fin 3 := ![(0, 1), (1, 0), (1, 2), (2, 1), (3, 0), (3, 2), (4, 1), (5, 0), (5, 2)]
/-- the sets `A` with `l_x = e_A` -/
def bs : Fin 9 → Finset (Fin 4) := ![{0, 1}, {0}, {0, 1, 2}, {0, 2}, {2}, {0, 2, 3}, {2, 3}, {3}, {1, 2, 3}]
/-- the reflections of the places -/
def swl : Fin 9 → Equiv.Perm (Fin 4) := ![Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 1 3, Equiv.swap 0 3, Equiv.swap 2 3, Equiv.swap 0 1, Equiv.swap 2 1, Equiv.swap 3 1, Equiv.swap 2 0]
/-- `F_t` as a permutation -/
def Fc (t : ℤ) : Equiv.Perm (Fin 4) := (Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 2 3)) ^ (t / 2) * if t % 2 = 0 then 1 else Equiv.swap 1 2

theorem ex_perm : ∀ A B : Finset (Fin 4), A.card = B.card → ∃ g : S4, B.image g = A := by decide +kernel

section Sys

variable {cs : CoxeterSystem (CoxeterMatrix.A 3) S4} {χ : Bicolouring cs} (h3 : IsA3 cs χ)

include h3

theorem Fw_c (t : ℤ) : Fw χ t = Fc t := by unfold Fw Fc; rw [prod_f h3, prod_t h3]

theorem lv_c (x : ℤ × Fin 3) : lv χ x = eA ((Finset.univ.filter fun z => z ≤ x.2.castSucc).image (Fc x.1)) := by
  unfold lv; rw [Fw_c h3, fund h3, act_eA h3]

theorem lv_pl (j : Fin 9) : lv χ (pl j) = eA (bs j) := by
  rw [lv_c h3]; congr 1; revert j; decide

theorem pl_P (j : Fin 9) : IsPl χ (pl j) := by
  unfold IsPl; rw [h3.2]; revert j; decide

theorem pl_sur {x : ℤ × Fin 3} (hx : IsPl χ x) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ 5) : ∃ j, x = pl j := by
  unfold IsPl at hx; rw [h3.2] at hx
  obtain ⟨t, i⟩ := x
  dsimp only at hx h0 h1
  have h2 : ∀ (t : Fin 6) (i : Fin 3), decide (i ≠ 1) = decide (((t : ℕ) : ℤ) % 2 = 1) → ∃ j, ((t : ℕ) : ℤ) = (pl j).1 ∧ i = (pl j).2 := by decide
  obtain ⟨j, hj1, hj2⟩ := h2 ⟨t.toNat, by omega⟩ i (by dsimp only; rw [Int.toNat_of_nonneg h0]; exact hx)
  refine ⟨j, Prod.ext ?_ hj2⟩
  rw [← hj1]; dsimp only; rw [Int.toNat_of_nonneg h0]

theorem sx_pl (j : Fin 9) : sx χ (pl j) = swl j := by
  rw [sx_conj, Fw_c h3, h3.1]; revert j; decide

theorem pair_pl (j k : Fin 9) : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (dv χ (pl j)) (lv χ (pl k)) = 0 ↔ (bs k).image (swl j) = bs k := by
  have hr := dv_root cs χ (pl j)
  have h1 := RootApi.rootRefl_apply cs hr (lv χ (pl k))
  have h2 : F16.rootRefl cs (dv χ (pl j)) = swl j := sx_pl h3 j
  rw [h2] at h1
  constructor
  · intro h
    rw [h, mul_zero, zero_smul, sub_zero, lv_pl h3, act_eA h3] at h1
    exact eA_inj (Finset.card_image_of_injective _ (swl j).injective) h1
  · intro h
    rw [lv_pl h3, act_eA h3, h] at h1
    have h4 := sub_eq_self.1 h1.symm
    rw [smul_eq_zero] at h4
    rw [lv_pl h3]
    rcases h4 with h4 | h4
    · linarith
    · exact absurd h4 (F16.Glue.root_ne_zero cs hr)

theorem star_rev : IsStar χ (Fin.rev : Fin 3 → Fin 3) := by
  intro i
  rw [ord h3, Fw_c h3]
  apply P4TR.E_inj
  funext z
  have r : ∀ (j : Fin 3) (z : Fin 4), P4TR.E (simpleRoot j) z = (if z = j.castSucc then 1 else 0) - (if z = j.succ then 1 else 0) := by
    intro j z
    rw [crd_E]; unfold crd simpleRoot
    rw [Fin.sum_univ_three]
    fin_cases j <;> fin_cases z <;> simp [Fin.ext_iff]
  have hF : ∀ z, (Fc ((4 : ℕ) : ℤ))⁻¹ z = Fin.rev z := by decide
  rw [P4TR.E_act cs h3.1, P4TR.E_neg, Pi.neg_apply, r, r, hF]
  fin_cases i <;> fin_cases z <;> simp [Fin.ext_iff, Fin.val_rev]

/-- the vertex map of the place model, for `m = 1` and type `A_3` -/
structure VS (V : ℤ × Fin 3 → (Fin 3 →₀ ℝ) → FussVtx (Fin 3)) : Prop where
  ray : ∀ x, IsPl χ x → ∀ A : Finset (Fin 4), A.card = (x.2 : ℕ) + 1 → V x (eA A) ∈ verts (cpfL cs χ 1) ∧
    ∀ b, FUSSRAY.ray χ 1 b (V x (eA A)) = rotL (Fin 3) (Real.pi * ((x.1 : ℝ) + if b then 1 else 0) / 6) (eA A, 0)
  sur : ∀ v ∈ verts (cpfL cs χ 1), ∃ (j : Fin 9) (A : Finset (Fin 4)), A.card = ((pl j).2 : ℕ) + 1 ∧ v = V (pl j) (eA A)
  eqv : ∀ x x', IsPl χ x → IsPl χ x' → ∀ A A' : Finset (Fin 4), A.card = (x.2 : ℕ) + 1 → A'.card = (x'.2 : ℕ) + 1 →
    (V x (eA A) = V x' (eA A') ↔ ∃ k : ℤ, x' = (x.1 + k * 6, if Even k then x.2 else x.2.rev) ∧ A' = if Even k then A else Aᶜ)
  act : ∀ x, IsPl χ x → ∀ A : Finset (Fin 4), A.card = (x.2 : ℕ) + 1 → ∀ w : S4, fuAct cs w (V x (eA A)) = V x (eA (A.image w))
  rot : ∀ x, IsPl χ x → ∀ A : Finset (Fin 4), A.card = (x.2 : ℕ) + 1 → fuR χ 1 (V x (eA A)) = V (x.1 - 2, x.2) (eA A)
  ref : ∀ x, IsPl χ x → ∀ A : Finset (Fin 4), A.card = (x.2 : ℕ) + 1 → S12 χ 1 false (V x (eA A)) = V (-x.1, x.2) (eA A)
  fac : ∀ f, f ∈ cpfL cs χ 1 ↔ ∃ (K : Finset (Fin 9)) (g : S4), (∀ j ∈ K, ∀ k ∈ K, j ≠ k → (pl j).1 ≤ (pl k).1 → (bs k).image (swl j) = bs k) ∧
    f = K.image fun j => V (pl j) (eA ((bs j).image g))

theorem compl_card {A : Finset (Fin 4)} {i : Fin 3} (h : A.card = (i : ℕ) + 1) : Aᶜ.card = (i.rev : ℕ) + 1 := by
  rw [Finset.card_compl, h, Fintype.card_fin, Fin.val_rev]; have := i.2; omega

theorem ex_VS : ∃ V, VS (χ := χ) V := by
  classical
  have hI := irr h3
  obtain ⟨st, V, h0, h1, h2, ⟨hv1, hv2, hv3⟩, h4, h5, h6, h7⟩ := FUSSPL.unitProof_FUSSPL (Fin 3) S4 (CoxeterMatrix.A 3) cs hI χ 1 le_rfl
  have hst : st = Fin.rev := (star_unique cs hI χ (fun i => (h0 i).2)).trans (star_unique cs hI χ (star_rev h3)).symm
  subst hst
  have ho := ord h3
  -- each `e_A` of the right size is a point of the place
  have hg : ∀ (x : ℤ × Fin 3) (A : Finset (Fin 4)), A.card = (x.2 : ℕ) + 1 → ∃ g : S4, σr cs g (lv χ x) = eA A := by
    intro x A hA
    have hc : A.card = ((Finset.univ.filter fun z => z ≤ x.2.castSucc).image (Fc x.1)).card := by
      rw [hA, Finset.card_image_of_injective _ (Fc x.1).injective]
      generalize x.2 = i; revert i; decide
    obtain ⟨g, hg⟩ := ex_perm A _ hc
    exact ⟨g, by rw [lv_c h3, act_eA h3, hg]⟩
  have hsg : ∀ (k : ℤ) (A : Finset (Fin 4)), sgv k (eA A) = eA (if Even k then A else Aᶜ) := by
    intro k A
    by_cases h : Even k
    · rw [sgv_even h, ite_eq_left h]
    · rw [sgv_odd h, ite_eq_right h, eA_compl]
  have hshk : ∀ (k : ℤ) (x : ℤ × Fin 3), shk χ Fin.rev 1 k x = (x.1 + k * 6, if Even k then x.2 else x.2.rev) := by
    intro k x
    unfold shk; rw [ho]; push_cast; norm_num
  have heqv : ∀ x x', IsPl χ x → IsPl χ x' → ∀ A A' : Finset (Fin 4), A.card = (x.2 : ℕ) + 1 → A'.card = (x'.2 : ℕ) + 1 →
      (V x (eA A) = V x' (eA A') ↔ ∃ k : ℤ, x' = (x.1 + k * 6, if Even k then x.2 else x.2.rev) ∧ A' = if Even k then A else Aᶜ) := by
    intro x x' hx hx' A A' hA hA'
    obtain ⟨g, hg1⟩ := hg x A hA
    obtain ⟨g', hg2⟩ := hg x' A' hA'
    rw [← hg1, ← hg2, hv3 x x' hx hx' g g', hg1, hg2]
    refine exists_congr fun k => ?_
    rw [hshk, show ((1 : ℕ) : ℤ) * k = k by push_cast; ring, hsg]
    refine and_congr_right fun hk => ⟨fun h => ?_, fun h => by rw [h]⟩
    refine eA_inj ?_ h
    have h9 := congrArg Prod.snd hk
    dsimp only at h9
    rw [hA', h9]
    by_cases h8 : Even k
    · rw [ite_eq_left h8, ite_eq_left h8, hA]
    · rw [ite_eq_right h8, ite_eq_right h8, compl_card h3 hA]
  refine ⟨V, ⟨?_, ?_, heqv, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx A hA
    obtain ⟨g, hg1⟩ := hg x A hA
    rw [← hg1]
    refine ⟨(hv1 x hx g).1, fun b => ?_⟩
    rw [(hv1 x hx g).2 b, ho]
    congr 2
    push_cast; ring
  · intro v hv
    obtain ⟨x, g, hx, hx0, hx1, rfl⟩ := hv2 v hv
    obtain ⟨j, rfl⟩ := pl_sur h3 hx hx0 (by rw [ho] at hx1; push_cast at hx1; omega)
    refine ⟨j, (bs j).image g, ?_, by rw [lv_pl h3, act_eA h3]⟩
    rw [Finset.card_image_of_injective _ g.injective]; exact (by decide : ∀ j, (bs j).card = ((pl j).2 : ℕ) + 1) j
  · intro x hx A hA w
    obtain ⟨g, hg1⟩ := hg x A hA
    have := (h5 x hx g _ rfl).1 w
    rw [hg1, act_eA h3] at this
    exact this
  · intro x hx A hA
    obtain ⟨g, hg1⟩ := hg x A hA
    have := (h5 x hx g _ rfl).2.1
    rw [hg1, ← eA_compl] at this
    rw [this]
    have hP : IsPl χ (up χ Fin.rev x) := (h1 x hx).1.1
    have hx2 : IsPl χ (x.1 - 2, x.2) := by unfold IsPl at hx ⊢; rw [hx]; dsimp only; rw [show (x.1 - 2) % 2 = x.1 % 2 by omega]
    symm
    refine (heqv _ _ hx2 hP A Aᶜ hA (compl_card h3 hA)).2 ⟨1, ?_, by simp⟩
    unfold up; rw [ho]; refine Prod.ext ?_ (by simp)
    push_cast; ring
  · intro x hx A hA
    obtain ⟨g, hg1⟩ := hg x A hA
    have := (h5 x hx g _ rfl).2.2
    rw [hg1] at this
    exact this
  · intro f
    rw [h6 0 f]
    constructor
    · rintro ⟨C, g, hC, rfl⟩
      let K : Finset (Fin 9) := Finset.univ.filter fun j => pl j ∈ C
      have hKC : C = K.image pl := by
        ext x
        rw [Finset.mem_image]
        constructor
        · intro hx
          obtain ⟨hP, h0', h1'⟩ := hC.1 x hx
          obtain ⟨j, rfl⟩ := pl_sur h3 hP h0' (by rw [ho] at h1'; push_cast at h1'; omega)
          exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact (Finset.mem_filter.1 hj).2
      refine ⟨K, g, ?_, ?_⟩
      · intro j hj k hk hne hle
        have hinj : Function.Injective pl := by decide
        exact (pair_pl h3 j k).1 (hC.2 _ (Finset.mem_filter.1 hj).2 _ (Finset.mem_filter.1 hk).2 (fun h => hne (hinj h)) hle)
      · rw [hKC, Finset.image_image]
        refine Finset.image_congr fun j _ => ?_
        dsimp only [Function.comp]
        rw [lv_pl h3, act_eA h3]
    · rintro ⟨K, g, hK, rfl⟩
      refine ⟨K.image pl, g, ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
        refine ⟨pl_P h3 j, ?_⟩
        rw [ho]; exact (by decide : ∀ j, 0 ≤ (pl j).1 ∧ (pl j).1 ≤ 0 + ((1 : ℕ) : ℤ) * ((4 : ℕ) : ℤ) + 1) j
      · intro x hx y hy hne hle
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
        exact (pair_pl h3 j k).2 (hK j hj k hk (fun h => hne (by rw [h])) hle)
      · rw [Finset.image_image]
        refine Finset.image_congr fun j _ => ?_
        dsimp only [Function.comp]
        rw [lv_pl h3, act_eA h3]

end Sys

end EXA3

namespace EXA3

/-- the 42 codes of the vertices: `16 j + (the bits of A)` -/
def validL : List ℕ := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 65, 66, 68, 72, 87, 91, 93, 94, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120, 135, 139, 141, 142]

/-- the 631 faces, each as the list of the codes of its vertices -/
def facesL : List (List ℕ) := [
  [], [3], [5], [6], [9], [10], [12], [17], [18], [20], [24], [39], [43], [45], [46], [51], [53], [54], [57], [58], [60], [65], [66], [68], [72], [87], [91], [93], [94],
  [99], [101], [102], [105], [106], [108], [113], [114], [116], [120], [135], [139], [141], [142], [3, 17], [3, 18], [3, 39], [3, 43], [3, 116], [3, 120], [3, 141],
  [3, 142], [5, 17], [5, 20], [5, 39], [5, 45], [5, 114], [5, 120], [5, 139], [5, 142], [6, 18], [6, 20], [6, 39], [6, 46], [6, 113], [6, 120], [6, 139], [6, 141],
  [9, 17], [9, 24], [9, 43], [9, 45], [9, 114], [9, 116], [9, 135], [9, 142], [10, 18], [10, 24], [10, 43], [10, 46], [10, 113], [10, 116], [10, 135], [10, 141],
  [12, 20], [12, 24], [12, 45], [12, 46], [12, 113], [12, 114], [12, 135], [12, 139], [17, 39], [17, 43], [17, 45], [17, 51], [17, 53], [17, 57], [17, 87], [17, 91],
  [17, 93], [17, 114], [17, 116], [17, 120], [18, 39], [18, 43], [18, 46], [18, 51], [18, 54], [18, 58], [18, 87], [18, 91], [18, 94], [18, 113], [18, 116], [18, 120],
  [20, 39], [20, 45], [20, 46], [20, 53], [20, 54], [20, 60], [20, 87], [20, 93], [20, 94], [20, 113], [20, 114], [20, 120], [24, 43], [24, 45], [24, 46], [24, 57],
  [24, 58], [24, 60], [24, 91], [24, 93], [24, 94], [24, 113], [24, 114], [24, 116], [39, 51], [39, 53], [39, 54], [39, 65], [39, 66], [39, 68], [39, 139], [39, 141],
  [39, 142], [43, 51], [43, 57], [43, 58], [43, 65], [43, 66], [43, 72], [43, 135], [43, 141], [43, 142], [45, 53], [45, 57], [45, 60], [45, 65], [45, 68], [45, 72],
  [45, 135], [45, 139], [45, 142], [46, 54], [46, 58], [46, 60], [46, 66], [46, 68], [46, 72], [46, 135], [46, 139], [46, 141], [51, 65], [51, 66], [51, 87], [51, 91],
  [53, 65], [53, 68], [53, 87], [53, 93], [54, 66], [54, 68], [54, 87], [54, 94], [57, 65], [57, 72], [57, 91], [57, 93], [58, 66], [58, 72], [58, 91], [58, 94],
  [60, 68], [60, 72], [60, 93], [60, 94], [65, 87], [65, 91], [65, 93], [65, 99], [65, 101], [65, 105], [65, 135], [65, 139], [65, 141], [66, 87], [66, 91], [66, 94],
  [66, 99], [66, 102], [66, 106], [66, 135], [66, 139], [66, 142], [68, 87], [68, 93], [68, 94], [68, 101], [68, 102], [68, 108], [68, 135], [68, 141], [68, 142],
  [72, 91], [72, 93], [72, 94], [72, 105], [72, 106], [72, 108], [72, 139], [72, 141], [72, 142], [87, 99], [87, 101], [87, 102], [87, 113], [87, 114], [87, 116],
  [91, 99], [91, 105], [91, 106], [91, 113], [91, 114], [91, 120], [93, 101], [93, 105], [93, 108], [93, 113], [93, 116], [93, 120], [94, 102], [94, 106], [94, 108],
  [94, 114], [94, 116], [94, 120], [99, 113], [99, 114], [99, 135], [99, 139], [101, 113], [101, 116], [101, 135], [101, 141], [102, 114], [102, 116], [102, 135],
  [102, 142], [105, 113], [105, 120], [105, 139], [105, 141], [106, 114], [106, 120], [106, 139], [106, 142], [108, 116], [108, 120], [108, 141], [108, 142], [113, 135],
  [113, 139], [113, 141], [114, 135], [114, 139], [114, 142], [116, 135], [116, 141], [116, 142], [120, 139], [120, 141], [120, 142], [3, 17, 39], [3, 17, 43],
  [3, 17, 116], [3, 17, 120], [3, 18, 39], [3, 18, 43], [3, 18, 116], [3, 18, 120], [3, 39, 141], [3, 39, 142], [3, 43, 141], [3, 43, 142], [3, 116, 141], [3, 116, 142],
  [3, 120, 141], [3, 120, 142], [5, 17, 39], [5, 17, 45], [5, 17, 114], [5, 17, 120], [5, 20, 39], [5, 20, 45], [5, 20, 114], [5, 20, 120], [5, 39, 139], [5, 39, 142],
  [5, 45, 139], [5, 45, 142], [5, 114, 139], [5, 114, 142], [5, 120, 139], [5, 120, 142], [6, 18, 39], [6, 18, 46], [6, 18, 113], [6, 18, 120], [6, 20, 39], [6, 20, 46],
  [6, 20, 113], [6, 20, 120], [6, 39, 139], [6, 39, 141], [6, 46, 139], [6, 46, 141], [6, 113, 139], [6, 113, 141], [6, 120, 139], [6, 120, 141], [9, 17, 43],
  [9, 17, 45], [9, 17, 114], [9, 17, 116], [9, 24, 43], [9, 24, 45], [9, 24, 114], [9, 24, 116], [9, 43, 135], [9, 43, 142], [9, 45, 135], [9, 45, 142], [9, 114, 135],
  [9, 114, 142], [9, 116, 135], [9, 116, 142], [10, 18, 43], [10, 18, 46], [10, 18, 113], [10, 18, 116], [10, 24, 43], [10, 24, 46], [10, 24, 113], [10, 24, 116],
  [10, 43, 135], [10, 43, 141], [10, 46, 135], [10, 46, 141], [10, 113, 135], [10, 113, 141], [10, 116, 135], [10, 116, 141], [12, 20, 45], [12, 20, 46], [12, 20, 113],
  [12, 20, 114], [12, 24, 45], [12, 24, 46], [12, 24, 113], [12, 24, 114], [12, 45, 135], [12, 45, 139], [12, 46, 135], [12, 46, 139], [12, 113, 135], [12, 113, 139],
  [12, 114, 135], [12, 114, 139], [17, 39, 51], [17, 39, 53], [17, 43, 51], [17, 43, 57], [17, 45, 53], [17, 45, 57], [17, 51, 87], [17, 51, 91], [17, 53, 87],
  [17, 53, 93], [17, 57, 91], [17, 57, 93], [17, 87, 114], [17, 87, 116], [17, 91, 114], [17, 91, 120], [17, 93, 116], [17, 93, 120], [18, 39, 51], [18, 39, 54],
  [18, 43, 51], [18, 43, 58], [18, 46, 54], [18, 46, 58], [18, 51, 87], [18, 51, 91], [18, 54, 87], [18, 54, 94], [18, 58, 91], [18, 58, 94], [18, 87, 113],
  [18, 87, 116], [18, 91, 113], [18, 91, 120], [18, 94, 116], [18, 94, 120], [20, 39, 53], [20, 39, 54], [20, 45, 53], [20, 45, 60], [20, 46, 54], [20, 46, 60],
  [20, 53, 87], [20, 53, 93], [20, 54, 87], [20, 54, 94], [20, 60, 93], [20, 60, 94], [20, 87, 113], [20, 87, 114], [20, 93, 113], [20, 93, 120], [20, 94, 114],
  [20, 94, 120], [24, 43, 57], [24, 43, 58], [24, 45, 57], [24, 45, 60], [24, 46, 58], [24, 46, 60], [24, 57, 91], [24, 57, 93], [24, 58, 91], [24, 58, 94],
  [24, 60, 93], [24, 60, 94], [24, 91, 113], [24, 91, 114], [24, 93, 113], [24, 93, 116], [24, 94, 114], [24, 94, 116], [39, 51, 65], [39, 51, 66], [39, 53, 65],
  [39, 53, 68], [39, 54, 66], [39, 54, 68], [39, 65, 139], [39, 65, 141], [39, 66, 139], [39, 66, 142], [39, 68, 141], [39, 68, 142], [43, 51, 65], [43, 51, 66],
  [43, 57, 65], [43, 57, 72], [43, 58, 66], [43, 58, 72], [43, 65, 135], [43, 65, 141], [43, 66, 135], [43, 66, 142], [43, 72, 141], [43, 72, 142], [45, 53, 65],
  [45, 53, 68], [45, 57, 65], [45, 57, 72], [45, 60, 68], [45, 60, 72], [45, 65, 135], [45, 65, 139], [45, 68, 135], [45, 68, 142], [45, 72, 139], [45, 72, 142],
  [46, 54, 66], [46, 54, 68], [46, 58, 66], [46, 58, 72], [46, 60, 68], [46, 60, 72], [46, 66, 135], [46, 66, 139], [46, 68, 135], [46, 68, 141], [46, 72, 139],
  [46, 72, 141], [51, 65, 87], [51, 65, 91], [51, 66, 87], [51, 66, 91], [53, 65, 87], [53, 65, 93], [53, 68, 87], [53, 68, 93], [54, 66, 87], [54, 66, 94],
  [54, 68, 87], [54, 68, 94], [57, 65, 91], [57, 65, 93], [57, 72, 91], [57, 72, 93], [58, 66, 91], [58, 66, 94], [58, 72, 91], [58, 72, 94], [60, 68, 93], [60, 68, 94],
  [60, 72, 93], [60, 72, 94], [65, 87, 99], [65, 87, 101], [65, 91, 99], [65, 91, 105], [65, 93, 101], [65, 93, 105], [65, 99, 135], [65, 99, 139], [65, 101, 135],
  [65, 101, 141], [65, 105, 139], [65, 105, 141], [66, 87, 99], [66, 87, 102], [66, 91, 99], [66, 91, 106], [66, 94, 102], [66, 94, 106], [66, 99, 135], [66, 99, 139],
  [66, 102, 135], [66, 102, 142], [66, 106, 139], [66, 106, 142], [68, 87, 101], [68, 87, 102], [68, 93, 101], [68, 93, 108], [68, 94, 102], [68, 94, 108],
  [68, 101, 135], [68, 101, 141], [68, 102, 135], [68, 102, 142], [68, 108, 141], [68, 108, 142], [72, 91, 105], [72, 91, 106], [72, 93, 105], [72, 93, 108],
  [72, 94, 106], [72, 94, 108], [72, 105, 139], [72, 105, 141], [72, 106, 139], [72, 106, 142], [72, 108, 141], [72, 108, 142], [87, 99, 113], [87, 99, 114],
  [87, 101, 113], [87, 101, 116], [87, 102, 114], [87, 102, 116], [91, 99, 113], [91, 99, 114], [91, 105, 113], [91, 105, 120], [91, 106, 114], [91, 106, 120],
  [93, 101, 113], [93, 101, 116], [93, 105, 113], [93, 105, 120], [93, 108, 116], [93, 108, 120], [94, 102, 114], [94, 102, 116], [94, 106, 114], [94, 106, 120],
  [94, 108, 116], [94, 108, 120], [99, 113, 135], [99, 113, 139], [99, 114, 135], [99, 114, 139], [101, 113, 135], [101, 113, 141], [101, 116, 135], [101, 116, 141],
  [102, 114, 135], [102, 114, 142], [102, 116, 135], [102, 116, 142], [105, 113, 139], [105, 113, 141], [105, 120, 139], [105, 120, 141], [106, 114, 139],
  [106, 114, 142], [106, 120, 139], [106, 120, 142], [108, 116, 141], [108, 116, 142], [108, 120, 141], [108, 120, 142]]

end EXA3

namespace EXA3

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "S4" => Equiv.Perm (Fin 4)

/-! ### The coded model -/

/-- the bits of a set of letters -/
def mk (A : Finset (Fin 4)) : ℕ := (if 0 ∈ A then 1 else 0) + (if 1 ∈ A then 2 else 0) + (if 2 ∈ A then 4 else 0) + (if 3 ∈ A then 8 else 0)
/-- the set with given bits -/
def dc (m : ℕ) : Finset (Fin 4) := Finset.univ.filter fun z => m.testBit z
/-- the place of a code -/
def pj (c : ℕ) : Fin 9 := Fin.ofNat 9 (c / 16)
/-- the set of a code -/
def pA (c : ℕ) : Finset (Fin 4) := dc (c % 16)
/-- the code of a vertex -/
def cd (j : Fin 9) (A : Finset (Fin 4)) : ℕ := 16 * j + mk A

theorem dc_mk : ∀ A, dc (mk A) = A := by decide +kernel
theorem mk_lt : ∀ A, mk A < 16 := by decide +kernel
theorem pj_cd (j : Fin 9) (A : Finset (Fin 4)) : pj (cd j A) = j := by
  have := mk_lt A; have h := j.2
  apply Fin.ext
  unfold pj cd
  rw [Fin.val_ofNat]
  omega
theorem pA_cd (j : Fin 9) (A : Finset (Fin 4)) : pA (cd j A) = A := by
  have := mk_lt A
  unfold pA cd
  rw [show (16 * (j : ℕ) + mk A) % 16 = mk A by omega, dc_mk]

theorem valid_card : ∀ c ∈ validL, (pA c).card = ((pl (pj c)).2 : ℕ) + 1 := by decide +kernel
theorem valid_cd : ∀ c ∈ validL, cd (pj c) (pA c) = c := by decide +kernel
theorem cd_valid : ∀ j : Fin 9, ∀ A : Finset (Fin 4), A.card = ((pl j).2 : ℕ) + 1 → cd j A ∈ validL := by decide +kernel
theorem faces_valid : ∀ l ∈ facesL, (∀ c ∈ l, c ∈ validL) ∧ l.Pairwise (· < ·) ∧ l.length ≤ 3 := by decide +kernel

/-- a number for a list of codes -/
def ky (l : List ℕ) : ℕ := l.foldl (fun k c => 256 * k + c + 1) 0

theorem faces_chain : (facesL.map ky).IsChain (· < ·) := by decide +kernel
theorem faces_nodup : facesL.Nodup := by
  have h := faces_chain.pairwise
  exact List.Nodup.of_map ky (h.imp fun h => h.ne)

/-- the code list of the face over `K` for `g` -/
def ls (K : Finset (Fin 9)) (g : S4) : List ℕ := ((List.finRange 9).filter fun j => j ∈ K).map fun j => cd j ((bs j).image g)

/-- the compatible pairs -/
def cok (K : Finset (Fin 9)) : Prop := ∀ j ∈ K, ∀ k ∈ K, j ≠ k → (pl j).1 ≤ (pl k).1 → (bs k).image (swl j) = bs k
instance (K : Finset (Fin 9)) : Decidable (cok K) := by unfold cok; infer_instance

theorem ls_mem : ∀ K : Finset (Fin 9), cok K → ∀ g : S4, ls K g ∈ facesL := by decide +kernel
theorem ls_sur : ∀ l ∈ facesL, cok (l.map pj).toFinset ∧ ∃ g : S4, ls (l.map pj).toFinset g = l := by decide +kernel

end EXA3

namespace EXA3

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "S4" => Equiv.Perm (Fin 4)

/-! ### The faces and the vertices in the coded model -/

/-- the vertex of a code -/
noncomputable def ph (V : ℤ × Fin 3 → (Fin 3 →₀ ℝ) → FussVtx (Fin 3)) (c : ℕ) : FussVtx (Fin 3) := V (pl (pj c)) (eA (pA c))

/-- the face of a list of codes -/
noncomputable def Im (V : ℤ × Fin 3 → (Fin 3 →₀ ℝ) → FussVtx (Fin 3)) (l : List ℕ) : Finset (FussVtx (Fin 3)) := l.toFinset.image (ph V)

theorem pl_inj : Function.Injective pl := by decide

section Sys

variable {cs : CoxeterSystem (CoxeterMatrix.A 3) S4} {χ : Bicolouring cs} (h3 : IsA3 cs χ) {V : ℤ × Fin 3 → (Fin 3 →₀ ℝ) → FussVtx (Fin 3)} (hV : VS (χ := χ) V)

include h3 hV

theorem ph_cd (j : Fin 9) (A : Finset (Fin 4)) : ph V (cd j A) = V (pl j) (eA A) := by unfold ph; rw [pj_cd, pA_cd]

theorem win_eq {j k : Fin 9} {A A' : Finset (Fin 4)} (hA : A.card = ((pl j).2 : ℕ) + 1) (hA' : A'.card = ((pl k).2 : ℕ) + 1) (h : V (pl j) (eA A) = V (pl k) (eA A')) : j = k ∧ A = A' := by
  obtain ⟨n, h1, h2⟩ := (hV.eqv _ _ (pl_P h3 j) (pl_P h3 k) A A' hA hA').1 h
  have h4 := congrArg Prod.fst h1
  dsimp only at h4
  have hw : ∀ j, 0 ≤ (pl j).1 ∧ (pl j).1 ≤ 5 := by decide
  have h5 := hw j; have h6 := hw k
  obtain rfl : n = 0 := by omega
  rw [ite_eq_left (by decide)] at h1 h2
  exact ⟨pl_inj (by rw [h1, zero_mul, add_zero]), h2.symm⟩

theorem ph_inj {c c' : ℕ} (hc : c ∈ validL) (hc' : c' ∈ validL) (h : ph V c = ph V c') : c = c' := by
  obtain ⟨h1, h2⟩ := win_eq h3 hV (valid_card c hc) (valid_card c' hc') h
  rw [← valid_cd c hc, ← valid_cd c' hc', h1, h2]

theorem ph_vert {c : ℕ} (hc : c ∈ validL) : ph V c ∈ verts (cpfL cs χ 1) := (hV.ray _ (pl_P h3 _) _ (valid_card c hc)).1

theorem ph_sur {v : FussVtx (Fin 3)} (hv : v ∈ verts (cpfL cs χ 1)) : ∃ c ∈ validL, v = ph V c := by
  obtain ⟨j, A, hA, rfl⟩ := hV.sur v hv
  exact ⟨cd j A, cd_valid j A hA, (ph_cd h3 hV j A).symm⟩

theorem Im_ls (K : Finset (Fin 9)) (g : S4) : Im V (ls K g) = K.image fun j => V (pl j) (eA ((bs j).image g)) := by
  unfold Im ls
  ext v
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, (ph_cd h3 hV _ _).symm⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, ⟨j, hj, rfl⟩, ph_cd h3 hV _ _⟩

theorem face_list (f : Finset (FussVtx (Fin 3))) : f ∈ cpfL cs χ 1 ↔ ∃ l ∈ facesL, f = Im V l := by
  rw [hV.fac]
  constructor
  · rintro ⟨K, g, hK, rfl⟩; exact ⟨ls K g, ls_mem K hK g, (Im_ls h3 hV K g).symm⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨h1, g, h2⟩ := ls_sur l hl
    refine ⟨_, g, h1, ?_⟩
    rw [← Im_ls h3 hV]
    exact congrArg (Im V) h2.symm

omit h3 hV in
theorem list_ext {l l' : List ℕ} (h : l.Pairwise (· < ·)) (h' : l'.Pairwise (· < ·)) (he : l.toFinset = l'.toFinset) : l = l' := by
  have h1 : l.Nodup := h.imp fun h => h.ne
  have h2 : l'.Nodup := h'.imp fun h => h.ne
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup h1 h2).2 fun a => by rw [← List.mem_toFinset, he, List.mem_toFinset]
  exact hp.eq_of_pairwise (fun a b _ _ h3 h4 => absurd h3 (not_lt.2 h4.le)) h h'

theorem ph_injOn {l : List ℕ} (hl : ∀ c ∈ l, c ∈ validL) : Set.InjOn (ph V) (l.toFinset : Set ℕ) := fun c hc c' hc' h =>
  ph_inj h3 hV (hl c (List.mem_toFinset.1 (Finset.mem_coe.1 hc))) (hl c' (List.mem_toFinset.1 (Finset.mem_coe.1 hc'))) h

theorem Im_inj {l l' : List ℕ} (hl : l ∈ facesL) (hl' : l' ∈ facesL) (h : Im V l = Im V l') : l = l' := by
  obtain ⟨a1, a2, -⟩ := faces_valid l hl
  obtain ⟨b1, b2, -⟩ := faces_valid l' hl'
  refine list_ext a2 b2 ?_
  have key : ∀ {l l' : List ℕ}, (∀ c ∈ l, c ∈ validL) → (∀ c ∈ l', c ∈ validL) → Im V l = Im V l' → l.toFinset ⊆ l'.toFinset := by
    intro l l' a b h c hc
    have h5 : ph V c ∈ Im V l' := by rw [← h]; exact Finset.mem_image_of_mem _ hc
    obtain ⟨c', hc', h6⟩ := Finset.mem_image.1 h5
    rw [ph_inj h3 hV (a c (List.mem_toFinset.1 hc)) (b c' (List.mem_toFinset.1 hc')) h6.symm]; exact hc'
  exact Finset.Subset.antisymm (key a1 b1 h) (key b1 a1 h.symm)

end Sys

/-! ### Counting the faces of an orbit complex -/

/-- the list `l` is kept by `τ` -/
def invL (τ : ℕ → ℕ) (l : List ℕ) : Bool := l.all (fun c => l.contains (τ c)) && l.all fun c => l.any fun c' => τ c' == c
/-- the number of the orbits of `τ` on `l` -/
def orL (τ : ℕ → ℕ) (l : List ℕ) : ℕ := (l.toFinset.image fun v => (Finset.range l.toFinset.card).image fun i => τ^[i] v).card
/-- the number of the kept faces with `k` orbits -/
def cnt (τ : ℕ → ℕ) (k : ℕ) : ℕ := (facesL.filter fun l => invL τ l && decide (orL τ l = k)).length

theorem invL_iff (τ : ℕ → ℕ) (l : List ℕ) : invL τ l = true ↔ l.toFinset.image τ = l.toFinset := by
  unfold invL
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    ext c
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c', hc', rfl⟩; exact List.mem_toFinset.2 (h1 c' (List.mem_toFinset.1 hc'))
    · intro hc; obtain ⟨c', hc', h⟩ := h2 c (List.mem_toFinset.1 hc); exact ⟨c', List.mem_toFinset.2 hc', h⟩
  · intro h
    constructor
    · intro c hc
      have := Finset.mem_image_of_mem τ (List.mem_toFinset.2 hc)
      rw [h] at this; exact List.mem_toFinset.1 this
    · intro c hc
      have h1 := List.mem_toFinset.2 hc
      rw [← h] at h1
      obtain ⟨c', hc', h2⟩ := Finset.mem_image.1 h1
      exact ⟨c', List.mem_toFinset.1 hc', h2⟩

theorem orbN_le {X : Type} (g : X → X) (t : Finset X) : N3Mixed.orbN g t ≤ t.card := by classical unfold N3Mixed.orbN; exact Finset.card_image_le

/-- the faces of the orbit complex of one map with `k` vertices are the kept faces with `k` orbits -/
theorem orbit_faces {V : Type} [LinearOrder V] {Y : Finset (Finset V)} {T : V → V} (hY : IsComplex Y) (k : ℕ) :
    Set.BijOn (fun A : Finset (AtomOf V) => A.biUnion AtomOf.val) {A | A ∈ orbitS Y {T} ∧ A.card = k} {t | t ∈ Y ∧ t.image T = t ∧ N3Mixed.orbN T t = k} := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro A ⟨hA, hk⟩
    have h1 := mem_orbitS.1 hA
    exact ⟨h1.2, inv_singleton.1 (union_inv h1.1), (ROTLEV.card_orbN hY hA).trans hk⟩
  · rintro A ⟨hA, _⟩ B ⟨hB, _⟩ h
    exact ROTHOM.face_ext hY hA hB h
  · rintro t ⟨ht1, ht2, ht3⟩
    have hU : (((atomsS Y {T}).filter fun a => a ⊆ t).map (AtomOf.emb V)).biUnion AtomOf.val = t := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨a, ⟨ha, hat⟩, rfl⟩, hv⟩; exact hat hv
      · intro hv
        obtain ⟨a, ha, hat, hva⟩ := exists_atomS hY ht1 (inv_singleton.2 ht2) hv
        exact ⟨_, ⟨a, ⟨ha, hat⟩, rfl⟩, hva⟩
    have hm : ((atomsS Y {T}).filter fun a => a ⊆ t).map (AtomOf.emb V) ∈ orbitS Y {T} :=
      mem_orbitS.2 ⟨Finset.map_subset_map.2 (Finset.filter_subset _ _), by rw [hU]; exact ht1⟩
    exact ⟨_, ⟨hm, by rw [← ROTLEV.card_orbN hY hm, hU, ht3]⟩, hU⟩

section Sys

variable {cs : CoxeterSystem (CoxeterMatrix.A 3) S4} {χ : Bicolouring cs} (h3 : IsA3 cs χ) {V : ℤ × Fin 3 → (Fin 3 →₀ ℝ) → FussVtx (Fin 3)} (hV : VS (χ := χ) V)

omit h3 hV in
theorem isC (h3 : IsA3 cs χ) : IsComplex (cpfL cs χ 1) := cpf_cx (QQ cs (irr h3) χ) (χ := χ) rfl le_rfl

include h3 hV

/-- a kept face in the coded model -/
theorem kept {T : FussVtx (Fin 3) → FussVtx (Fin 3)} {τ : ℕ → ℕ} (hT : ∀ c ∈ validL, T (ph V c) = ph V (τ c)) (hτ : ∀ c ∈ validL, τ c ∈ validL) {l : List ℕ} (hl : l ∈ facesL) :
    ((Im V l).image T = Im V l ↔ invL τ l = true) ∧ ((Im V l).image T = Im V l → N3Mixed.orbN T (Im V l) = orL τ l) := by
  classical
  obtain ⟨a1, a2, -⟩ := faces_valid l hl
  have hv : ∀ c ∈ l.toFinset, c ∈ validL := fun c hc => a1 c (List.mem_toFinset.1 hc)
  have e : (Im V l).image T = (l.toFinset.image τ).image (ph V) := by
    unfold Im
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun c hc => hT c (hv c hc)
  have h1 : (Im V l).image T = Im V l ↔ l.toFinset.image τ = l.toFinset := by
    rw [e]
    constructor
    · intro h
      have hinj : Set.InjOn (ph V) (validL.toFinset : Set ℕ) := ph_injOn h3 hV fun c hc => hc
      apply Finset.coe_injective
      refine (hinj.image_eq_image_iff ?_ ?_).1 ?_
      · intro c hc
        obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
        exact List.mem_toFinset.2 (hτ c' (hv c' hc'))
      · intro c hc; exact List.mem_toFinset.2 (hv c (Finset.mem_coe.1 hc))
      · rw [← Finset.coe_image, ← Finset.coe_image]; exact congrArg _ h
    · intro h; rw [h]; rfl
  refine ⟨h1.trans (invL_iff τ l).symm, fun h => ?_⟩
  have h2 := h1.1 h
  have h4 := N3Mixed.orbN_img (T := T) (φ := ph V) (g := τ) (t := l.toFinset) (by convert h2) (ph_injOn h3 hV a1) (fun c hc => hT c (hv c hc))
  have h5 : N3Mixed.orbN τ l.toFinset = orL τ l := by unfold N3Mixed.orbN orL; congr!
  rw [← h5, ← h4]
  unfold Im; congr!

theorem count_faces {T : FussVtx (Fin 3) → FussVtx (Fin 3)} {τ : ℕ → ℕ} (hT : ∀ c ∈ validL, T (ph V c) = ph V (τ c)) (hτ : ∀ c ∈ validL, τ c ∈ validL) (k : ℕ) :
    ((orbitS (cpfL cs χ 1) {T}).filter fun A => A.card = k).card = cnt τ k := by
  classical
  have h1 := orbit_faces (T := T) (isC h3) k
  have h2 : Set.BijOn (Im V) {l | l ∈ facesL ∧ (invL τ l && decide (orL τ l = k)) = true} {t | t ∈ cpfL cs χ 1 ∧ t.image T = t ∧ N3Mixed.orbN T t = k} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro l ⟨hl, h⟩
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨a, b⟩ := kept h3 hV hT hτ hl
      exact ⟨(face_list h3 hV _).2 ⟨l, hl, rfl⟩, a.2 h.1, (b (a.2 h.1)).trans h.2⟩
    · rintro l ⟨hl, _⟩ l' ⟨hl', _⟩ h; exact Im_inj h3 hV hl hl' h
    · rintro t ⟨ht, ht2, ht3⟩
      obtain ⟨l, hl, rfl⟩ := (face_list h3 hV _).1 ht
      obtain ⟨a, b⟩ := kept h3 hV hT hτ hl
      refine ⟨l, ⟨hl, ?_⟩, rfl⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨a.1 ht2, (b ht2).symm.trans ht3⟩
  have e1 : ((orbitS (cpfL cs χ 1) {T}).filter fun A => A.card = k).card = {A | A ∈ orbitS (cpfL cs χ 1) {T} ∧ A.card = k}.ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
  have e2 : cnt τ k = {l | l ∈ facesL ∧ (invL τ l && decide (orL τ l = k)) = true}.ncard := by
    unfold cnt
    rw [← List.toFinset_card_of_nodup (faces_nodup.filter _), ← Set.ncard_coe_finset]
    congr 1; ext l; simp
  have c1 := h1.injOn.ncard_image
  have c2 := h2.injOn.ncard_image
  rw [h1.image_eq] at c1
  rw [h2.image_eq] at c2
  rw [e1, e2, ← c1, c2]

theorem small {T : FussVtx (Fin 3) → FussVtx (Fin 3)} {A : Finset (AtomOf (FussVtx (Fin 3)))} (hA : A ∈ orbitS (cpfL cs χ 1) {T}) : A.card ≤ 3 := by
  classical
  have hY := isC h3
  have h1 := ROTLEV.card_orbN hY hA
  rw [← h1]
  have h2 := (mem_orbitS.1 hA).2
  obtain ⟨l, hl, h⟩ := (face_list h3 hV _).1 h2
  rw [h]
  refine (orbN_le _ _).trans ?_
  unfold Im
  refine Finset.card_image_le.trans (List.toFinset_card_le l |>.trans (faces_valid l hl).2.2)

/-- the face numbers of an orbit complex from the coded model -/
theorem hasF_of {T : FussVtx (Fin 3) → FussVtx (Fin 3)} {τ : ℕ → ℕ} (hT : ∀ c ∈ validL, T (ph V c) = ph V (τ c)) (hτ : ∀ c ∈ validL, τ c ∈ validL) {a b c : ℕ}
    (h : (cnt τ 1, cnt τ 2, cnt τ 3) = (a, b, c)) : HasF (orbitS (cpfL cs χ 1) {T}) (a, b, c) := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h2, h4⟩ := Prod.mk.inj h2
  refine ⟨?_, ?_, ?_, ?_, fun A hA => small h3 hV hA⟩
  · exact (orbitS_isComplex (isC h3)).1
  · rw [count_faces h3 hV hT hτ, h1]
  · rw [count_faces h3 hV hT hτ, h2]
  · rw [count_faces h3 hV hT hτ, h4]

end Sys

/-! ### The maps in the coded model -/

def cW (w : S4) (c : ℕ) : ℕ := cd (pj c) ((pA c).image w)
def cR (c : ℕ) : ℕ := cd (![6, 8, 7, 0, 1, 2, 3, 4, 5] (pj c)) (if (pl (pj c)).1 < 2 then (pA c)ᶜ else pA c)
def cS (c : ℕ) : ℕ := cd (![0, 8, 7, 6, 5, 4, 3, 2, 1] (pj c)) (if (pl (pj c)).1 = 0 then pA c else (pA c)ᶜ)

theorem cR_valid : ∀ c ∈ validL, cR c ∈ validL := by decide +kernel
theorem cS_valid : ∀ c ∈ validL, cS c ∈ validL := by decide +kernel
theorem cW_valid : ∀ w : S4, ∀ c ∈ validL, cW w c ∈ validL := by decide +kernel

section Sys

variable {cs : CoxeterSystem (CoxeterMatrix.A 3) S4} {χ : Bicolouring cs} (h3 : IsA3 cs χ) {V : ℤ × Fin 3 → (Fin 3 →₀ ℝ) → FussVtx (Fin 3)} (hV : VS (χ := χ) V)
include h3 hV

theorem hW (w : S4) : ∀ c ∈ validL, fuAct cs w (ph V c) = ph V (cW w c) := by
  intro c hc
  unfold cW
  rw [ph_cd h3 hV]
  exact hV.act _ (pl_P h3 _) _ (valid_card c hc) w

theorem hR : ∀ c ∈ validL, fuR χ 1 (ph V c) = ph V (cR c) := by
  intro c hc
  have hA := valid_card c hc
  unfold cR
  rw [ph_cd h3 hV]
  refine (hV.rot _ (pl_P h3 _) _ hA).trans ?_
  generalize pj c = j at hA ⊢
  generalize pA c = A at hA ⊢
  have hP : IsPl χ ((pl j).1 - 2, (pl j).2) := by
    have h := pl_P h3 j; unfold IsPl at h ⊢; rw [h]; dsimp only; rw [show ((pl j).1 - 2) % 2 = (pl j).1 % 2 by omega]
  have key : ∀ j : Fin 9, pl (![6, 8, 7, 0, 1, 2, 3, 4, 5] j) = if (pl j).1 < 2 then ((pl j).1 - 2 + 1 * 6, (pl j).2.rev) else ((pl j).1 - 2 + 0 * 6, (pl j).2) := by decide
  have hk := key j
  by_cases h : (pl j).1 < 2
  · rw [ite_eq_left h] at hk ⊢
    refine (hV.eqv _ _ hP (pl_P h3 _) _ _ hA ?_).2 ⟨1, by rw [hk]; simp, by simp⟩
    rw [hk]; exact compl_card h3 hA
  · rw [ite_eq_right h] at hk ⊢
    exact (hV.eqv _ _ hP (pl_P h3 _) _ _ hA (by rw [hk]; exact hA)).2 ⟨0, by rw [hk]; simp, by simp⟩

theorem hS : ∀ c ∈ validL, S12 χ 1 false (ph V c) = ph V (cS c) := by
  intro c hc
  have hA := valid_card c hc
  unfold cS
  rw [ph_cd h3 hV]
  refine (hV.ref _ (pl_P h3 _) _ hA).trans ?_
  generalize pj c = j at hA ⊢
  generalize pA c = A at hA ⊢
  have hP : IsPl χ (-(pl j).1, (pl j).2) := by
    have h := pl_P h3 j; unfold IsPl at h ⊢; rw [h]; dsimp only; refine decide_eq_decide.2 ?_; omega
  have key : ∀ j : Fin 9, pl (![0, 8, 7, 6, 5, 4, 3, 2, 1] j) = if (pl j).1 = 0 then (-(pl j).1 + 0 * 6, (pl j).2) else (-(pl j).1 + 1 * 6, (pl j).2.rev) := by decide
  have hk := key j
  by_cases h : (pl j).1 = 0
  · rw [ite_eq_left h] at hk ⊢
    exact (hV.eqv _ _ hP (pl_P h3 _) _ _ hA (by rw [hk]; exact hA)).2 ⟨0, by rw [hk]; simp, by simp⟩
  · rw [ite_eq_right h] at hk ⊢
    refine (hV.eqv _ _ hP (pl_P h3 _) _ _ hA ?_).2 ⟨1, by rw [hk]; simp, by simp⟩
    rw [hk]; exact compl_card h3 hA

theorem hS1 (w : S4) : ∀ c ∈ validL, S12 χ 1 false (fuAct cs w (ph V c)) = ph V (cS (cW w c)) := fun c hc => by
  rw [hW h3 hV w c hc, hS h3 hV _ (cW_valid w c hc)]

theorem S12_t (v : FussVtx (Fin 3)) : S12 χ 1 true v = fuR χ 1 (S12 χ 1 false v) := Function.iterate_succ_apply' _ _ _

theorem hS2 (w : S4) : ∀ c ∈ validL, S12 χ 1 true (fuAct cs w (ph V c)) = ph V (cR (cS (cW w c))) := fun c hc => by
  rw [S12_t h3 hV, hS1 h3 hV w c hc, hR h3 hV _ (cS_valid _ (cW_valid w c hc))]

theorem hRn (n : ℕ) (w : S4) : ∀ c ∈ validL, rotT χ 1 (n, w) (ph V c) = ph V (cR^[n] (cW w c)) ∧ cR^[n] (cW w c) ∈ validL := by
  intro c hc
  induction n with
  | zero => exact ⟨hW h3 hV w c hc, cW_valid w c hc⟩
  | succ n ih =>
    have e : rotT χ 1 (n + 1, w) (ph V c) = fuR χ 1 (rotT χ 1 (n, w) (ph V c)) := Function.iterate_succ_apply' _ _ _
    rw [e, Function.iterate_succ_apply', ih.1]
    exact ⟨hR h3 hV _ ih.2, cR_valid _ ih.2⟩

end Sys

end EXA3

namespace EXA3

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "S4" => Equiv.Perm (Fin 4)

/-! ### The evaluation over the finite complex: the face numbers -/

/-- the three numbers of a map of the codes -/
def f3 (τ : ℕ → ℕ) : ℕ × ℕ × ℕ := (cnt τ 1, cnt τ 2, cnt τ 3)

theorem ev_S1 : ∀ w : S4, f3 (fun c => cS (cW w c)) = tb (6, 0, 0) (4, 0, 0) (6, 0, 0) (0, 0, 0) (0, 0, 0) w := by decide +kernel
theorem ev_S2 : ∀ w : S4, f3 (fun c => cR (cS (cW w c))) = tb (8, 12, 0) (8, 10, 0) (12, 16, 0) (2, 0, 0) (2, 0, 0) w := by decide +kernel
theorem ev_R0 : ∀ w : S4, f3 (fun c => cR^[0] (cW w c)) = tb (42, 252, 336) (18, 42, 0) (6, 0, 0) (6, 0, 0) (0, 0, 0) w := by decide +kernel
theorem ev_R1 : ∀ w : S4, f3 (fun c => cR^[1] (cW w c)) = (0, 0, 0) := by decide +kernel
theorem ev_R2 : ∀ w : S4, f3 (fun c => cR^[2] (cW w c)) = tb (0, 0, 0) (0, 0, 0) (0, 0, 0) (6, 0, 0) (0, 0, 0) w := by decide +kernel
theorem ev_R3 : ∀ w : S4, f3 (fun c => cR^[3] (cW w c)) = tb (0, 0, 0) (6, 0, 0) (24, 48, 0) (0, 0, 0) (6, 0, 0) w := by decide +kernel
theorem ev_R4 : ∀ w : S4, f3 (fun c => cR^[4] (cW w c)) = tb (0, 0, 0) (0, 0, 0) (0, 0, 0) (6, 0, 0) (0, 0, 0) w := by decide +kernel
theorem ev_R5 : ∀ w : S4, f3 (fun c => cR^[5] (cW w c)) = (0, 0, 0) := by decide +kernel

/-! ### The numbers of `w` -/

theorem prove_classes : CLASSES := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem fm_K1 : ∀ w : S4, tb (6, 0, 0) (4, 0, 0) (6, 0, 0) (0, 0, 0) (0, 0, 0) w = (np2 w + n2 w, 0, 0) := by decide +kernel
theorem fm_K2 : ∀ w : S4, tb (8, 12, 0) (8, 10, 0) (12, 16, 0) (2, 0, 0) (2, 0, 0) w =
    (2 * n1 w + nq2 w + 2 * n2 w, n1 w * (n1 w - 1) + 2 * n1 w * n2 w + (if n2 w = 4 then 4 * nq2 w else 0), 0) := by decide +kernel
/-- `1 + a + b + c` -/
def tot (F : ℕ × ℕ × ℕ) : ℕ := 1 + F.1 + F.2.1 + F.2.2
theorem fm_R0 : ∀ w : S4, tot (tb (42, 252, 336) (18, 42, 0) (6, 0, 0) (6, 0, 0) (0, 0, 0) w) = 1 + 6 * n1 w + 3 * np2 w + tb (252 + 336) 42 0 0 0 w := by decide +kernel
theorem fm_R3 : ∀ w : S4, tot (tb (0, 0, 0) (6, 0, 0) (24, 48, 0) (0, 0, 0) (6, 0, 0) w) = 1 + 3 * nq2 w + 3 * n2 w + tb 0 0 48 0 0 w := by decide +kernel

theorem hasF_sum {V R : Type} [AddCommMonoid R] {K : Finset (Finset V)} {F : ℕ × ℕ × ℕ} (h : HasF K F) (φ : ℕ → R) :
    ∑ A ∈ K, φ A.card = φ 0 + F.1 • φ 1 + F.2.1 • φ 2 + F.2.2 • φ 3 := by
  classical
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have e0 : (K.filter fun A => A.card = 0).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨∅, ?_⟩
    ext A; rw [Finset.mem_filter, Finset.mem_singleton, Finset.card_eq_zero]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
  have h5 := Finset.sum_fiberwise_of_maps_to (s := K) (t := Finset.range 4) (g := Finset.card) (fun A hA => Finset.mem_range.2 (Nat.lt_succ_of_le (h4 A hA))) (fun A => φ A.card)
  rw [← h5]
  have h6 : ∀ k, ∑ A ∈ K.filter (fun A => A.card = k), φ A.card = (K.filter fun A => A.card = k).card • φ k := by
    intro k
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.1 hA).2]
  simp only [h6, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [e0, h1, h2, h3, one_smul]

theorem hasF_card {V : Type} {K : Finset (Finset V)} {F : ℕ × ℕ × ℕ} (h : HasF K F) : K.card = tot F := by
  have := hasF_sum h (fun _ => (1 : ℕ))
  rw [Finset.card_eq_sum_ones, this]; unfold tot; simp

theorem hasF_zero {V : Type} {K : Finset (Finset V)} (h : HasF K (0, 0, 0)) : K = {∅} := by
  have h1 := hasF_card h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have h0 := h.1
  rw [ha, Finset.mem_singleton] at h0
  rw [ha, h0]

section Sys

variable {cs : CoxeterSystem (CoxeterMatrix.A 3) S4} {χ : Bicolouring cs} (h3 : IsA3 cs χ) {V : ℤ × Fin 3 → (Fin 3 →₀ ℝ) → FussVtx (Fin 3)} (hV : VS (χ := χ) V)

include h3

theorem np_val (j : ℤ) : (((-j) % LL χ 1).toNat) = ((-j) % 6).toNat := by
  unfold LL; rw [ord h3]; norm_num

theorem thP_eq (j : ℤ) (w : S4) (n : ℕ) (hn : ((-j) % 6).toNat = n) : thP χ 1 (j, w) = rotT χ 1 (n, w) := by
  unfold thP; dsimp only; rw [np_val h3, hn]

include hV

theorem KR_F (j : ℤ) (w : S4) (n : ℕ) (hn : ((-j) % 6).toNat = n) {F : ℕ × ℕ × ℕ} (h : f3 (fun c => cR^[n] (cW w c)) = F) : HasF (KR χ j w) F := by
  unfold KR
  rw [thP_eq h3 j w n hn]
  exact hasF_of h3 hV (fun c hc => (hRn h3 hV n w c hc).1) (fun c hc => (hRn h3 hV n w c hc).2) h

theorem Im_card {l : List ℕ} (hl : l ∈ facesL) : (Im V l).card = l.length := by
  obtain ⟨a1, a2, -⟩ := faces_valid l hl
  unfold Im
  rw [Finset.card_image_of_injOn (ph_injOn h3 hV a1), List.toFinset_card_of_nodup (a2.imp fun h => h.ne)]

theorem whole : HasF (cpfL cs χ 1) (42, 252, 336) := by
  classical
  have h1 : ∀ k, ((cpfL cs χ 1).filter fun A => A.card = k).card = (facesL.filter fun l => l.length = k).length := by
    intro k
    have e : (cpfL cs χ 1).filter (fun A => A.card = k) = (facesL.filter fun l => l.length = k).toFinset.image (Im V) := by
      ext A
      rw [Finset.mem_filter, face_list h3 hV, Finset.mem_image]
      constructor
      · rintro ⟨⟨l, hl, rfl⟩, h⟩
        rw [Im_card h3 hV hl] at h
        exact ⟨l, by simp [hl, h], rfl⟩
      · rintro ⟨l, hl, rfl⟩
        have hl' : l ∈ facesL ∧ l.length = k := by simpa using hl
        exact ⟨⟨l, hl'.1, rfl⟩, by rw [Im_card h3 hV hl'.1, hl'.2]⟩
    rw [e, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (faces_nodup.filter _)]
    intro l hl l' hl' h
    have a : l ∈ facesL ∧ l.length = k := by simpa using hl
    have b : l' ∈ facesL ∧ l'.length = k := by simpa using hl'
    exact Im_inj h3 hV a.1 b.1 h
  refine ⟨(isC h3).1, ?_, ?_, ?_, ?_⟩
  · rw [h1]; decide +kernel
  · rw [h1]; decide +kernel
  · rw [h1]; decide +kernel
  · intro A hA
    obtain ⟨l, hl, rfl⟩ := (face_list h3 hV A).1 hA
    rw [Im_card h3 hV hl]; exact (faces_valid l hl).2.2

end Sys

end EXA3

namespace EXA3

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "σr" => F16.CoxeterSystem.geometricRepresentation
local notation "S4" => Equiv.Perm (Fin 4)

/-! ### Vectors -/

theorem crd_three (v : Fin 3 →₀ ℝ) : crd v 0 = v 0 ∧ crd v 1 = v 1 - v 0 ∧ crd v 2 = v 2 - v 1 ∧ crd v 3 = -v 2 := by
  unfold crd
  simp only [Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Fin.ext_iff] <;> ring

theorem crd_inj : Function.Injective crd := fun v v' h => P4TR.E_inj (by rw [crd_E, crd_E, h])

theorem crd_add (v v' : Fin 3 →₀ ℝ) : crd (v + v') = crd v + crd v' := by
  funext z; unfold crd; simp only [Pi.add_apply, Finsupp.add_apply, Fin.sum_univ_three]; ring
theorem crd_smul (c : ℝ) (v : Fin 3 →₀ ℝ) : crd (c • v) = c • crd v := by
  funext z; unfold crd; simp only [Pi.smul_apply, Finsupp.smul_apply, Fin.sum_univ_three, smul_eq_mul]; ring
theorem crd_neg (v : Fin 3 →₀ ℝ) : crd (-v) = -crd v := by
  funext z; unfold crd; simp only [Pi.neg_apply, Finsupp.neg_apply, Fin.sum_univ_three]; ring

theorem crd_simple (j : Fin 3) (z : Fin 4) : crd (simpleRoot j) z = (if z = j.castSucc then 1 else 0) - (if z = j.succ then 1 else 0) := by
  unfold crd simpleRoot
  rw [Fin.sum_univ_three]
  fin_cases j <;> fin_cases z <;> simp [Fin.ext_iff]

theorem ex_sys : ∃ (cs : CoxeterSystem (CoxeterMatrix.A 3) S4) (χ : Bicolouring cs), IsA3 cs χ := by
  refine ⟨B3Address.standardSystem 3, ⟨fun i => decide (i ≠ 1), ?_⟩, B3Address.standard_simple 3, fun i => rfl⟩
  intro i j h
  rw [B3Address.standard_simple, B3Address.standard_simple]
  have key : ∀ i j : Fin 3, decide (i ≠ 1) = decide (j ≠ 1) → Equiv.swap i.castSucc i.succ * Equiv.swap j.castSucc j.succ = Equiv.swap j.castSucc j.succ * Equiv.swap i.castSucc i.succ := by decide
  exact key i j h

theorem prove_vectors : VECTORS := by
  refine ⟨ex_sys, DICTA.path_irreducible (by norm_num), fun cs χ h3 => ⟨ord h3, ?_, crd_inj, crd_eA, eA_compl, fund h3, act_eA h3, lv_pl h3 0, lv_pl h3 1, lv_pl h3 2, lv_pl h3 3, lv_pl h3 5, lv_pl h3 7, ?_, ?_⟩⟩
  · intro v
    obtain ⟨a, b, c, d⟩ := crd_three v
    rw [Fin.sum_univ_four, a, b, c, d]; ring
  · funext z
    unfold dv
    rw [← crd_E, P4TR.E_act cs h3.1, Fw_c h3, crd_E, crd_simple]
    fin_cases z <;> simp [show (Fc 1)⁻¹ 0 = 0 by decide, show (Fc 1)⁻¹ 1 = 2 by decide, show (Fc 1)⁻¹ 2 = 1 by decide, show (Fc 1)⁻¹ 3 = 3 by decide, Fin.ext_iff]
  · funext z
    unfold dv
    rw [← crd_E, P4TR.E_act cs h3.1, Fw_c h3, crd_E, crd_simple]
    fin_cases z <;> simp [show (Fc 3)⁻¹ 0 = 2 by decide, show (Fc 3)⁻¹ 1 = 3 by decide, show (Fc 3)⁻¹ 2 = 0 by decide, show (Fc 3)⁻¹ 3 = 1 by decide, Fin.ext_iff]

/-! ### The dimensions and the Euler numbers -/

section Sys

variable {cs : CoxeterSystem (CoxeterMatrix.A 3) S4} {χ : Bicolouring cs} (h3 : IsA3 cs χ)
include h3

theorem euler (j : ℤ) (w : S4) : LCTRE.rchi (KR χ j w) = -(-5) ^ Module.finrank ℂ (LinearMap.ker (AP cs χ 1 (j, w) - 1)) := by
  classical
  have hI := irr h3
  have ho := ord h3
  set k := np cs χ 1 j with hk
  have e1 : KR χ j w = orbitS (cpfL cs χ 1) {rotT χ 1 (k, w)} := rfl
  have h1 := N3Mixed.fullcount (Fin 3) S4 (CoxeterMatrix.A 3) cs hI χ 1 le_rfl w k
  unfold N3Mixed.Count at h1
  have e2 : cpfmOn cs χ 1 ⊤ = cpfL cs χ 1 := by
    unfold cpfmOn; exact Finset.filter_true_of_mem fun t _ v _ => Submodule.mem_top
  have e3 : Module.finrank ℝ (eigS χ 1 ⊤ {(k, w)}) = 2 * Module.finrank ℂ (LinearMap.ker (AP cs χ 1 (j, w) - 1)) := by
    have h4 := ROTLEV.finrank_EM cs χ 1 ∅ {(k, w)}
    rw [ROTLEV.fix_none, ROTLEV.EM_single] at h4
    rw [h4]
    have h5 : ROTLEV.EigC cs χ 1 (k, w) = LinearMap.ker (AP cs χ 1 (j, w) - 1) := by
      ext z
      rw [mem_kerA]
      unfold ROTLEV.EigC
      have hμ : Complex.exp (2 * Real.pi * Complex.I * k / (((1 : ℕ) : ℂ) * χ.order + 2)) = Complex.exp ((an cs χ 1 (k : ℝ) : ℝ) * Complex.I) := by
        congr 1; unfold an; push_cast; ring
      rw [Module.End.mem_eigenspace_iff, hμ, ← (ROTHOM.thE (Fin 3)).injective.eq_iff, thE_wL, thE_exp]
      exact Iff.rfl
    rw [h5]
  rw [e2, e3, Nat.mul_div_cancel_left _ (by norm_num), ho] at h1
  rw [e1, ROTLEV.rchi_orbN (isC h3)]
  norm_num at h1
  rw [← h1]

omit h3 in
theorem pow5 {a b : ℕ} (h : ((-5 : ℤ)) ^ a = (-5) ^ b) : a = b := by
  have h1 := congrArg Int.natAbs h
  rw [Int.natAbs_pow, Int.natAbs_pow] at h1
  exact Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num : 2 ≤ (-5 : ℤ).natAbs)) h1

omit h3 in
theorem rchi_F {V : Type} {K : Finset (Finset V)} {F : ℕ × ℕ × ℕ} (h : HasF K F) : LCTRE.rchi K = -1 + F.1 - F.2.1 + F.2.2 := by
  unfold LCTRE.rchi
  rw [hasF_sum h fun k => -((-1 : ℤ) ^ k)]
  simp only [nsmul_eq_mul]; ring

/-- the exponent from the face numbers -/
def eul (F : ℕ × ℕ × ℕ) : ℤ := -1 + F.1 - F.2.1 + F.2.2

theorem sdim (j : ℤ) (w : S4) : Module.finrank ℂ (LinearMap.ker (AP cs χ 1 (j, w) - 1)) =
    if j % 6 = 0 then tb 3 2 1 1 0 w else if j % 6 = 3 then tb 0 1 2 0 1 w else if j % 6 = 2 ∨ j % 6 = 4 then tb 0 0 0 1 0 w else 0 := by
  obtain ⟨V, hV⟩ := ex_VS h3
  have key : ∀ {F : ℕ × ℕ × ℕ} {n : ℕ}, HasF (KR χ j w) F → eul F = -(-5) ^ n → Module.finrank ℂ (LinearMap.ker (AP cs χ 1 (j, w) - 1)) = n := by
    intro F n h1 h2
    have h4 := euler h3 j w
    rw [rchi_F h1] at h4
    exact pow5 (neg_inj.1 (h4.symm.trans h2))
  have a0 : ∀ w : S4, eul (tb (42, 252, 336) (18, 42, 0) (6, 0, 0) (6, 0, 0) (0, 0, 0) w) = -(-5) ^ tb 3 2 1 1 0 w := by decide +kernel
  have a3 : ∀ w : S4, eul (tb (0, 0, 0) (6, 0, 0) (24, 48, 0) (0, 0, 0) (6, 0, 0) w) = -(-5) ^ tb 0 1 2 0 1 w := by decide +kernel
  have a2 : ∀ w : S4, eul (tb (0, 0, 0) (0, 0, 0) (0, 0, 0) (6, 0, 0) (0, 0, 0) w) = -(-5) ^ tb 0 0 0 1 0 w := by decide +kernel
  have hj0 := Int.emod_nonneg j (show (6 : ℤ) ≠ 0 by norm_num)
  have hj6 := Int.emod_lt_of_pos j (show (0 : ℤ) < 6 by norm_num)
  split_ifs with b0 b3 b2
  · exact key (KR_F h3 hV j w 0 (by omega) (ev_R0 w)) (a0 w)
  · exact key (KR_F h3 hV j w 3 (by omega) (ev_R3 w)) (a3 w)
  · rcases b2 with b2 | b2
    · exact key (KR_F h3 hV j w 4 (by omega) (ev_R4 w)) (a2 w)
    · exact key (KR_F h3 hV j w 2 (by omega) (ev_R2 w)) (a2 w)
  · rcases (show j % 6 = 5 ∨ j % 6 = 1 by omega) with b | b
    · exact key (KR_F h3 hV j w 1 (by omega) (ev_R1 w)) (by decide)
    · exact key (KR_F h3 hV j w 5 (by omega) (ev_R5 w)) (by decide)

omit h3 in
theorem rs_dim (K : Submodule ℂ (ROTHOM.VC (Fin 3))) : Module.finrank ℝ (K.restrictScalars ℝ) = 2 * Module.finrank ℂ K := by
  rw [← Complex.finrank_real_complex]
  exact (Module.finrank_mul_finrank ℝ ℂ K).symm

omit h3 in
theorem prod_dim (P : Submodule ℝ (Fin 3 →₀ ℝ)) : Module.finrank ℝ (P.prod P) = 2 * Module.finrank ℝ P := by
  let e : (P.prod P) ≃ₗ[ℝ] P × P :=
    { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun q => ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hf : Module.Free ℝ P := Module.Free.of_divisionRing ℝ P
  rw [e.finrank_eq, Module.finrank_prod, two_mul]

/-- the dimension of `Fix(u)` -/
theorem fixdim (u : S4) : Module.finrank ℝ (Fx cs u) = tb 3 2 1 1 0 u := by
  have h1 := sdim h3 0 u
  rw [ite_eq_left (by norm_num)] at h1
  rw [← h1]
  have e : (LinearMap.ker (AP cs χ 1 (0, u) - 1)).restrictScalars ℝ = ((Fx cs u).prod (Fx cs u)).comap (ROTHOM.thE (Fin 3) : ROTHOM.VC (Fin 3) →ₗ[ℝ] _) := by
    ext z
    rw [Submodule.restrictScalars_mem, mem_kerA, Submodule.mem_comap, Submodule.mem_prod, mem_Fx, mem_Fx, fixN_mod cs χ 1 (b := 0) (by have := np_mod cs χ 1 0; rwa [neg_zero] at this), fixN_zero]
    rfl
  have h2 := (LinearEquiv.ofSubmodule' (ROTHOM.thE (Fin 3)) ((Fx cs u).prod (Fx cs u))).finrank_eq
  rw [← e] at h2
  rw [prod_dim, rs_dim] at h2
  omega

end Sys

theorem prove_dimensions : DIMENSIONS := by
  intro cs χ h3 w
  refine ⟨?_, fun j => ⟨euler h3 j w, sdim h3 j w⟩⟩
  have e : σr cs w ^ 2 = σr cs (w * w) := by rw [map_mul, pow_two]
  rw [e]
  refine (fixdim h3 (w * w)).trans ?_
  have key : ∀ w : S4, tb 3 2 1 1 0 (w * w) = tb 3 3 3 1 1 w := by decide +kernel
  exact key w

/-! ### The cube -/

theorem bf_crd (v v' : Fin 3 →₀ ℝ) : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) v v' = 1 / 2 * ∑ z, crd v z * crd v' z := by
  have hd : ∀ v : Fin 3 →₀ ℝ, v = v 0 • simpleRoot 0 + v 1 • simpleRoot 1 + v 2 • simpleRoot 2 := by
    intro v; ext i; fin_cases i <;> simp [simpleRoot]
  have hb : ∀ i j : Fin 3, F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (simpleRoot i) (simpleRoot j) = if i = j then 1 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -(1 / 2) else 0 := by
    intro i j
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
    fin_cases i <;> fin_cases j <;> simp [CoxeterMatrix.A, Real.cos_pi_div_three]
  obtain ⟨a0, a1, a2, a3⟩ := crd_three v
  obtain ⟨b0, b1, b2, b3⟩ := crd_three v'
  rw [Fin.sum_univ_four, a0, a1, a2, a3, b0, b1, b2, b3]
  conv_lhs => rw [hd v, hd v']
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hb]
  norm_num
  ring

theorem crd_uv (i : Fin 3) (z : Fin 4) : crd (uv i) z = 1 / 2 * ((if z ∈ ({0, i.succ} : Finset (Fin 4)) then 1 else 0) - 1 / 2) := by
  unfold uv
  rw [crd_smul, Pi.smul_apply, crd_eA, smul_eq_mul, show (({0, i.succ} : Finset (Fin 4)).card : ℝ) = 2 by rw [show ({0, i.succ} : Finset (Fin 4)).card = 2 by revert i; decide]; norm_num]
  norm_num

instance (A : Finset (Fin 4)) : Decidable (Cor A) := by unfold Cor; infer_instance

theorem sg_pm (A : Finset (Fin 4)) (i : Fin 3) : sg A i = 1 ∨ sg A i = -1 := by unfold sg; split_ifs <;> simp

theorem corner (A : Finset (Fin 4)) (hA : Cor A) : eA A = ∑ i, (sg A i : ℝ) • uv i := by
  apply crd_inj
  funext z
  rw [Fin.sum_univ_three, crd_add, crd_add, crd_smul, crd_smul, crd_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, crd_uv, crd_eA]
  have key : ∀ A : Finset (Fin 4), Cor A → ∀ z : Fin 4, (if z ∈ A then (1 : ℚ) else 0) - (A.card : ℚ) / 4 =
      (sg A 0 : ℚ) * (1 / 2 * ((if z ∈ ({0, Fin.succ 0} : Finset (Fin 4)) then 1 else 0) - 1 / 2)) + (sg A 1 : ℚ) * (1 / 2 * ((if z ∈ ({0, Fin.succ 1} : Finset (Fin 4)) then 1 else 0) - 1 / 2)) +
        (sg A 2 : ℚ) * (1 / 2 * ((if z ∈ ({0, Fin.succ 2} : Finset (Fin 4)) then 1 else 0) - 1 / 2)) := by decide +kernel
  have h := congrArg (fun q : ℚ => (q : ℝ)) (key A hA z)
  push_cast [apply_ite (fun q : ℚ => (q : ℝ))] at h
  exact h

theorem half (A : Finset (Fin 4)) (hA : A.card = 2) : ∃ i, (1 / 2 : ℝ) • eA A = uv i ∨ (1 / 2 : ℝ) • eA A = -uv i := by
  have key : ∀ A : Finset (Fin 4), A.card = 2 → ∃ i : Fin 3, A = {0, i.succ} ∨ A = {0, i.succ}ᶜ := by decide +kernel
  obtain ⟨i, h | h⟩ := key A hA
  · exact ⟨i, Or.inl (by rw [h]; rfl)⟩
  · refine ⟨i, Or.inr ?_⟩
    rw [h, eA_compl, smul_neg]; rfl

/-- the vertex of `K_1` at `e_A` for `w = 1` -/
def c1 (A : Finset (Fin 4)) : ℕ := cd 0 A
/-- the vertex of `K_2` at `e_A` for `w = 1` -/
def c2 (A : Finset (Fin 4)) : ℕ := cd (if A.card = 1 then 8 else 7) Aᶜ

theorem ev_c1 : ∀ l ∈ facesL, invL (fun c => cS (cW 1 c)) l = true → (∀ c ∈ l, cS (cW 1 c) = c) ∧ (l = [] ∨ ∃ A : Finset (Fin 4), A.card = 2 ∧ l = [c1 A]) := by decide +kernel
theorem ev_c1' : [] ∈ facesL ∧ ∀ A : Finset (Fin 4), A.card = 2 → [c1 A] ∈ facesL ∧ c1 A ∈ validL ∧ cS (cW 1 (c1 A)) = c1 A := by decide +kernel
theorem ev_c2 : ∀ l ∈ facesL, invL (fun c => cR (cS (cW 1 c))) l = true → (∀ c ∈ l, cR (cS (cW 1 c)) = c) ∧
    (l = [] ∨ (∃ A : Finset (Fin 4), Cor A ∧ l = [c2 A]) ∨ ∃ A A' : Finset (Fin 4), Cor A ∧ Cor A' ∧ (Finset.univ.filter fun i => sg A i ≠ sg A' i).card = 1 ∧ l = [c2 A, c2 A']) := by decide +kernel
theorem ev_c2' : ∀ A : Finset (Fin 4), Cor A → [c2 A] ∈ facesL ∧ c2 A ∈ validL ∧ cR (cS (cW 1 (c2 A))) = c2 A := by decide +kernel
theorem ev_c2'' : ∀ A A' : Finset (Fin 4), (Cor A ∧ Cor A' ∧ (Finset.univ.filter fun i => sg A i ≠ sg A' i).card = 1) → ([c2 A, c2 A'] ∈ facesL ∨ [c2 A', c2 A] ∈ facesL) := by decide +kernel

/-- if the map fixes each point of the kept faces, the faces of the orbit complex are the kept faces with one-point atoms -/
theorem pt_faces {V : Type} [LinearOrder V] {Y : Finset (Finset V)} {T : V → V} (hY : IsComplex Y) (hfix : ∀ t ∈ Y, t.image T = t → ∀ v ∈ t, T v = v) (F : Finset (AtomOf V)) :
    F ∈ orbitS Y {T} ↔ ∃ t ∈ Y, t.image T = t ∧ F = t.image fun v => (⟨{v}⟩ : AtomOf V) := by
  classical
  have hat : ∀ t ∈ Y, t.image T = t → ∀ v ∈ t, ({v} : Finset V) ∈ atomsS Y {T} := by
    intro t ht hT v hv
    refine mem_atomsS.2 ⟨hY.2 _ ht _ (Finset.singleton_subset_iff.2 hv), Finset.singleton_nonempty v, inv_singleton.2 (by rw [Finset.image_singleton, hfix t ht hT v hv]), ?_⟩
    intro s _ hs hn _
    exact (Finset.subset_singleton_iff.1 hs).resolve_left hn.ne_empty
  have hU : ∀ t : Finset V, (t.image fun v => (⟨{v}⟩ : AtomOf V)).biUnion AtomOf.val = t := by
    intro t; ext v; simp
  have hmem : ∀ t ∈ Y, t.image T = t → (t.image fun v => (⟨{v}⟩ : AtomOf V)) ∈ orbitS Y {T} := by
    intro t ht hT
    refine mem_orbitS.2 ⟨?_, by convert ht; exact hU t⟩
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    exact Finset.mem_map.2 ⟨{v}, hat t ht hT v hv, rfl⟩
  constructor
  · intro hF
    have h1 := mem_orbitS.1 hF
    have hT := inv_singleton.1 (union_inv h1.1)
    refine ⟨_, h1.2, hT, ?_⟩
    refine ROTHOM.face_ext hY hF (hmem _ h1.2 hT) ?_
    exact (hU _).symm
  · rintro ⟨t, ht, hT, rfl⟩; exact hmem t ht hT

section Sys

variable {cs : CoxeterSystem (CoxeterMatrix.A 3) S4} {χ : Bicolouring cs} (h3 : IsA3 cs χ) {V : ℤ × Fin 3 → (Fin 3 →₀ ℝ) → FussVtx (Fin 3)} (hV : VS (χ := χ) V)
include h3 hV

/-- the faces of the orbit complex when the coded map fixes the codes of the kept lists -/
theorem pt_list {T : FussVtx (Fin 3) → FussVtx (Fin 3)} {τ : ℕ → ℕ} (hT : ∀ c ∈ validL, T (ph V c) = ph V (τ c)) (hτ : ∀ c ∈ validL, τ c ∈ validL)
    (hfix : ∀ l ∈ facesL, invL τ l = true → ∀ c ∈ l, τ c = c) (F : Finset (AtomOf (FussVtx (Fin 3)))) :
    F ∈ orbitS (cpfL cs χ 1) {T} ↔ ∃ l ∈ facesL, invL τ l = true ∧ F = l.toFinset.image fun c => (⟨{ph V c}⟩ : AtomOf (FussVtx (Fin 3))) := by
  classical
  have h1 : ∀ t ∈ cpfL cs χ 1, t.image T = t → ∀ v ∈ t, T v = v := by
    intro t ht hTt v hv
    obtain ⟨l, hl, rfl⟩ := (face_list h3 hV t).1 ht
    have h2 := (kept h3 hV hT hτ hl).1.1 hTt
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hv
    have hc' := List.mem_toFinset.1 hc
    rw [hT c ((faces_valid l hl).1 c hc'), hfix l hl h2 c hc']
  rw [pt_faces (isC h3) h1 F]
  constructor
  · rintro ⟨t, ht, hTt, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (face_list h3 hV t).1 ht
    refine ⟨l, hl, (kept h3 hV hT hτ hl).1.1 hTt, ?_⟩
    unfold Im; rw [Finset.image_image]; rfl
  · rintro ⟨l, hl, h, rfl⟩
    refine ⟨Im V l, (face_list h3 hV _).2 ⟨l, hl, rfl⟩, (kept h3 hV hT hτ hl).1.2 h, ?_⟩
    unfold Im; rw [Finset.image_image]; rfl

end Sys

theorem invL_fix {τ : ℕ → ℕ} {l : List ℕ} (h : ∀ c ∈ l, τ c = c) : invL τ l = true := by
  rw [invL_iff]
  exact (Finset.image_congr fun c hc => h c (List.mem_toFinset.1 hc)).trans Finset.image_id

theorem prove_cube : CUBE := by
  classical
  intro cs χ h3
  obtain ⟨V, hV⟩ := ex_VS h3
  refine ⟨?_, corner, ⟨?_, ?_, ?_⟩, half, ?_, ⟨fun A => ph V (c1 A), ?_, ?_⟩, ⟨fun A => ph V (c2 A), ?_, ?_⟩⟩
  · intro i j
    rw [bf_crd]
    simp only [crd_uv, Fin.sum_univ_four]
    have key : ∀ i j : Fin 3, (1 / 2 : ℚ) * (1 / 2 * ((if (0 : Fin 4) ∈ ({0, i.succ} : Finset (Fin 4)) then 1 else 0) - 1 / 2) * (1 / 2 * ((if (0 : Fin 4) ∈ ({0, j.succ} : Finset (Fin 4)) then 1 else 0) - 1 / 2)) +
        1 / 2 * ((if (1 : Fin 4) ∈ ({0, i.succ} : Finset (Fin 4)) then 1 else 0) - 1 / 2) * (1 / 2 * ((if (1 : Fin 4) ∈ ({0, j.succ} : Finset (Fin 4)) then 1 else 0) - 1 / 2)) +
        1 / 2 * ((if (2 : Fin 4) ∈ ({0, i.succ} : Finset (Fin 4)) then 1 else 0) - 1 / 2) * (1 / 2 * ((if (2 : Fin 4) ∈ ({0, j.succ} : Finset (Fin 4)) then 1 else 0) - 1 / 2)) +
        1 / 2 * ((if (3 : Fin 4) ∈ ({0, i.succ} : Finset (Fin 4)) then 1 else 0) - 1 / 2) * (1 / 2 * ((if (3 : Fin 4) ∈ ({0, j.succ} : Finset (Fin 4)) then 1 else 0) - 1 / 2))) = if i = j then 1 / 8 else 0 := by decide +kernel
    have h := congrArg (fun q : ℚ => (q : ℝ)) (key i j)
    push_cast [apply_ite (fun q : ℚ => (q : ℝ))] at h
    exact h
  · intro A _ i; exact sg_pm A i
  · have key : ∀ A A' : Finset (Fin 4), Cor A → Cor A' → (∀ i, sg A i = sg A' i) → A = A' := by decide +kernel
    exact fun A hA A' hA' h => key A A' hA hA' (congrFun h)
  · intro ε hε
    have key : ∀ b : Fin 3 → Bool, ∃ A : Finset (Fin 4), Cor A ∧ ∀ i, sg A i = if b i then 1 else -1 := by decide +kernel
    obtain ⟨A, hA, h⟩ := key fun i => decide (ε i = 1)
    refine ⟨A, hA, funext fun i => ?_⟩
    rw [h]
    rcases hε i with h1 | h1 <;> rw [h1] <;> decide
  · intro i
    refine ⟨{0, i.succ}, {0, i.succ}ᶜ, by revert i; decide, by revert i; decide, rfl, ?_⟩
    rw [eA_compl, smul_neg]; rfl
  · intro A hA
    obtain ⟨-, h2, -⟩ := ev_c1'.2 A hA
    refine ⟨ph_vert h3 hV h2, ?_⟩
    change ray χ 1 false (ph V (cd 0 A)) = _
    rw [ph_cd h3 hV, (hV.ray _ (pl_P h3 0) A hA).2 false]
    have e : Real.pi * (((pl 0).1 : ℝ) + if false = true then 1 else 0) / 6 = 0 := by simp [pl]
    rw [e, rotL_zero]
  · intro F
    have h1 := pt_list h3 hV (T := fun v => S12 χ 1 false (fuAct cs 1 v)) (hS1 h3 hV 1) (fun c hc => cS_valid _ (cW_valid 1 c hc)) (fun l hl h => (ev_c1 l hl h).1) F
    refine Iff.trans h1 ?_
    constructor
    · rintro ⟨l, hl, h, rfl⟩
      rcases (ev_c1 l hl h).2 with rfl | ⟨A, hA, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨A, hA, by simp⟩
    · rintro (rfl | ⟨A, hA, rfl⟩)
      · exact ⟨[], ev_c1'.1, rfl, rfl⟩
      · obtain ⟨a, b, c⟩ := ev_c1'.2 A hA
        exact ⟨[c1 A], a, invL_fix (by simpa using c), by simp⟩
  · intro A hA
    obtain ⟨-, h2, -⟩ := ev_c2' A hA
    refine ⟨ph_vert h3 hV h2, ?_⟩
    have h4 : ph V (c2 A) = V (-1, if A.card = 1 then 0 else 2) (eA A) := by
      unfold c2
      rw [ph_cd h3 hV]
      have hP : IsPl χ (-1, if A.card = 1 then (0 : Fin 3) else 2) := by unfold IsPl; rw [h3.2]; rcases hA with h | h <;> simp [h]
      have hc : A.card = (((-1 : ℤ), if A.card = 1 then (0 : Fin 3) else 2).2 : ℕ) + 1 := by
        rcases hA with h | h <;> rw [h] <;> rfl
      symm
      refine (hV.eqv _ _ hP (pl_P h3 _) A Aᶜ hc ?_).2 ⟨1, ?_, by simp⟩
      · rw [Finset.card_compl]; rcases hA with h | h <;> rw [h] <;> rfl
      · rcases hA with h | h <;> rw [h] <;> decide
    have hP : IsPl χ (-1, if A.card = 1 then (0 : Fin 3) else 2) := by unfold IsPl; rw [h3.2]; rcases hA with h | h <;> simp [h]
    have hc : A.card = (((-1 : ℤ), if A.card = 1 then (0 : Fin 3) else 2).2 : ℕ) + 1 := by
      rcases hA with h | h <;> rw [h] <;> rfl
    dsimp only
    rw [h4, (hV.ray _ hP A hc).2 true]
    have e : Real.pi * ((((-1 : ℤ), if A.card = 1 then (0 : Fin 3) else 2).1 : ℝ) + if true = true then 1 else 0) / 6 = 0 := by simp
    rw [e, rotL_zero]
  · intro F
    have h1 := pt_list h3 hV (T := fun v => S12 χ 1 true (fuAct cs 1 v)) (hS2 h3 hV 1) (fun c hc => cR_valid _ (cS_valid _ (cW_valid 1 c hc))) (fun l hl h => (ev_c2 l hl h).1) F
    refine Iff.trans h1 ?_
    constructor
    · rintro ⟨l, hl, h, rfl⟩
      rcases (ev_c2 l hl h).2 with rfl | ⟨A, hA, rfl⟩ | ⟨A, A', hA, hA', hd, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨A, hA, by simp⟩)
      · exact Or.inr (Or.inr ⟨A, A', hA, hA', hd, by simp⟩)
    · rintro (rfl | ⟨A, hA, rfl⟩ | ⟨A, A', hA, hA', hd, rfl⟩)
      · exact ⟨[], ev_c1'.1, rfl, rfl⟩
      · obtain ⟨a, b, c⟩ := ev_c2' A hA
        exact ⟨[c2 A], a, invL_fix (by simpa using c), by simp⟩
      · obtain ⟨-, -, c⟩ := ev_c2' A hA
        obtain ⟨-, -, c'⟩ := ev_c2' A' hA'
        rcases ev_c2'' A A' ⟨hA, hA', hd⟩ with a | a
        · exact ⟨_, a, invL_fix (by simpa using ⟨c, c'⟩), by simp⟩
        · exact ⟨_, a, invL_fix (by simpa using ⟨c', c⟩), by simp [Finset.pair_comm]⟩

end EXA3

namespace EXA3

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "S4" => Equiv.Perm (Fin 4)

/-! ### The labelled diagonals -/

/-- the labelled diagonal does not depend on the lift -/
theorem ldg_shift (x : ℤ × Fin 3) (k : ℤ) (A : Finset (Fin 4)) :
    ldg (x.1 + k * 6, if Even k then x.2 else x.2.rev) (if Even k then A else Aᶜ) = ldg x A := by
  obtain ⟨t, i⟩ := x
  have hi := i.2
  have z6 : ∀ a l : ℤ, ((a + 6 * l : ℤ) : ZMod 6) = (a : ZMod 6) := by
    intro a l; push_cast; rw [show (6 : ZMod 6) = 0 by decide, zero_mul, add_zero]
  rcases Int.even_or_odd k with h | h
  · obtain ⟨l, rfl⟩ := h
    have hE : Even (l + l) := ⟨l, rfl⟩
    simp only [ite_eq_left hE]
    unfold ldg dgA dgB
    dsimp only
    rw [show (t + (l + l) * 6 - ((i : ℕ) + 1 : ℤ)) / 2 = (t - ((i : ℕ) + 1 : ℤ)) / 2 + 6 * l by omega,
      show (t + (l + l) * 6 + ((i : ℕ) + 1 : ℤ)) / 2 + 1 = (t + ((i : ℕ) + 1 : ℤ)) / 2 + 1 + 6 * l by omega, z6, z6]
  · have hE : ¬ Even k := Int.not_even_iff_odd.2 h
    obtain ⟨l, rfl⟩ := h
    simp only [ite_eq_right hE]
    unfold ldg dgA dgB
    dsimp only
    have hr : ((i.rev : Fin 3) : ℕ) = 2 - (i : ℕ) := by rw [Fin.val_rev]; omega
    have hr' : (((i.rev : Fin 3) : ℕ) : ℤ) = 2 - (i : ℕ) := by rw [hr]; omega
    rw [hr', show (t + (2 * l + 1) * 6 - (2 - ((i : ℕ) : ℤ) + 1)) / 2 = (t + ((i : ℕ) + 1 : ℤ)) / 2 + 1 + 6 * l by omega,
      show (t + (2 * l + 1) * 6 + (2 - ((i : ℕ) : ℤ) + 1)) / 2 + 1 = (t - ((i : ℕ) + 1 : ℤ)) / 2 + 6 * (l + 1) by omega, z6, z6, hr, compl_compl,
      show 2 - (i : ℕ) + 3 = 5 - i by omega, show 5 - (2 - (i : ℕ)) = i + 3 by omega, Finset.pair_comm]

/-- the labelled diagonal of a code -/
def Dc (c : ℕ) : Finset (Finset (ZMod 6) × Finset (Fin 4)) := ldg (pl (pj c)) (pA c)

theorem Dc_cd (j : Fin 9) (A : Finset (Fin 4)) : Dc (cd j A) = ldg (pl j) A := by unfold Dc; rw [pj_cd, pA_cd]

theorem Dc_inj : ∀ c ∈ validL, ∀ c' ∈ validL, Dc c = Dc c' → c = c' := by decide +kernel

theorem Dc_R : ∀ w : S4, ∀ c ∈ validL, Dc (cR^[5] (cW w c)) = mv (fun k => k + 1) w (Dc c) := by decide +kernel
theorem Dc_S1 : ∀ w : S4, ∀ c ∈ validL, Dc (cS (cW w c)) = mv (fun k => 1 - k) w (Dc c) := by decide +kernel
theorem Dc_S2 : ∀ w : S4, ∀ c ∈ validL, Dc (cR (cS (cW w c))) = mv (fun k => -k) w (Dc c) := by decide +kernel

/-! ### Sets of corners as numbers -/

def msk (X : Finset (ZMod 6)) : ℕ :=
  (if 0 ∈ X then 1 else 0) + (if 1 ∈ X then 2 else 0) + (if 2 ∈ X then 4 else 0) + (if 3 ∈ X then 8 else 0) + (if 4 ∈ X then 16 else 0) + (if 5 ∈ X then 32 else 0)
def ums (m : ℕ) : Finset (ZMod 6) := Finset.univ.filter fun z => m.testBit z.val

theorem ums_msk : ∀ X, ums (msk X) = X := by decide +kernel
theorem msk_lt : ∀ X, msk X < 64 := by decide +kernel
theorem msk_ums : ∀ m < 64, msk (ums m) = m := by decide +kernel
theorem msk_sub : ∀ X Y, X ⊆ Y ↔ msk X &&& msk Y = msk X := by decide +kernel
theorem msk_inj {X Y : Finset (ZMod 6)} (h : msk X = msk Y) : X = Y := by rw [← ums_msk X, h, ums_msk]

/-- the two sides of the diagonal of a place of the window -/
def sA : Fin 9 → ℕ := ![39, 7, 47, 15, 14, 31, 30, 28, 62]
def sB : Fin 9 → ℕ := ![60, 61, 56, 57, 59, 49, 51, 55, 35]
theorem sA_eq : ∀ j, msk (sd (dgA (pl j)) ((pl j).2 + 3)) = sA j := by decide +kernel
theorem sB_eq : ∀ j, msk (sd (dgB (pl j)) (5 - (pl j).2)) = sB j := by decide +kernel

/-- the diagonal of a place of the window -/
def dgp (j : Fin 9) : Finset (Finset (ZMod 6)) := dg (pl j)
theorem dgp_inj : Function.Injective dgp := by decide +kernel
theorem dgp_all : Finset.univ.image dgp = Dgs := by decide +kernel

theorem nc_cok : ∀ j k : Fin 9, NC (dgp j) (dgp k) ↔ (j = k ∨ ((pl j).1 ≤ (pl k).1 ∧ (bs k).image (swl j) = bs k) ∨ ((pl k).1 ≤ (pl j).1 ∧ (bs j).image (swl k) = bs j)) := by
  unfold NC; decide +kernel
/-- the relation is symmetric at equal times -/
theorem same_time : ∀ j k : Fin 9, j ≠ k → (pl j).1 = (pl k).1 → (bs k).image (swl j) = bs k := by decide +kernel

theorem cok_iff (K : Finset (Fin 9)) : cok K ↔ ∀ d ∈ K.image dgp, ∀ d' ∈ K.image dgp, NC d d' := by
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h j hj k hk
    rw [nc_cok]
    by_cases hjk : j = k
    · exact Or.inl hjk
    · rcases le_total (pl j).1 (pl k).1 with h1 | h1
      · exact Or.inr (Or.inl ⟨h1, h j hj k hk hjk h1⟩)
      · exact Or.inr (Or.inr ⟨h1, h k hk j hj (Ne.symm hjk) h1⟩)
  · intro h j hj k hk hjk hle
    rcases (nc_cok j k).1 (h j hj k hk) with h1 | h1 | h1
    · exact absurd h1 hjk
    · exact h1.2
    · exact same_time j k hjk (le_antisymm hle h1.1)

/-! ### The polygons of a dissection as numbers -/

def okm (K : Finset (Fin 9)) (m : ℕ) : Bool := (List.finRange 9).all fun j => !decide (j ∈ K) || (m &&& sA j == m || m &&& sB j == m)
def pmax (L : List ℕ) : List ℕ := L.filter fun m => L.all fun m' => !(m &&& m' == m) || m' == m
def pm (K : Finset (Fin 9)) : List ℕ := pmax ((List.range 64).filter (okm K))

theorem okm_iff (K : Finset (Fin 9)) (X : Finset (ZMod 6)) : okm K (msk X) = true ↔ ∀ d ∈ K.image dgp, ∃ P ∈ d, X ⊆ P := by
  unfold okm
  rw [List.all_eq_true]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.mem_finRange, forall_true_left, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
  refine forall_congr' fun j => ?_
  have h : (∃ P ∈ dgp j, X ⊆ P) ↔ (msk X &&& sA j = msk X ∨ msk X &&& sB j = msk X) := by
    unfold dgp dg
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, msk_sub, sA_eq, sB_eq]
  rw [h]
  tauto

theorem mem_pm (K : Finset (Fin 9)) (m : ℕ) : m ∈ pm K ↔ m < 64 ∧ okm K m = true ∧ ∀ m' < 64, okm K m' = true → m &&& m' = m → m' = m := by
  unfold pm pmax
  simp only [List.mem_filter, List.mem_range, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun m' h4 h5 h6 => (h3 m' ⟨h4, h5⟩).resolve_left (fun h => h h6)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun m' h => ?_⟩
    by_cases h6 : m &&& m' = m
    · exact Or.inr (h3 m' h.1 h.2 h6)
    · exact Or.inl h6

theorem poly_iff (K : Finset (Fin 9)) (X : Finset (ZMod 6)) : Poly (K.image dgp) X ↔ msk X ∈ pm K := by
  rw [mem_pm, okm_iff]
  unfold Poly
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨msk_lt X, h1, fun m' h4 h5 h6 => ?_⟩
    rw [← msk_ums m' h4] at h5 h6 ⊢
    rw [h2 (ums m') ((msk_sub _ _).2 h6) ((okm_iff K _).1 h5)]
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, fun Y h3 h4 => msk_inj (h2 (msk Y) (msk_lt Y) ((okm_iff K Y).2 h4) ((msk_sub X Y).1 h3))⟩

/-! ### Labelled dissections as numbers -/

/-- the labels of the polygons on a side -/
def lb (F : Fin 4 → ℕ) (s : ℕ) : Finset (Fin 4) := Finset.univ.filter fun c => F c &&& s = F c
/-- each polygon with `k + 2` corners gets `k` labels -/
def cnd (K : Finset (Fin 9)) (F : Fin 4 → ℕ) : Prop := ∀ m ∈ pm K, (ums m).card = (Finset.univ.filter fun c => F c = m).card + 2
instance (K : Finset (Fin 9)) (F : Fin 4 → ℕ) : Decidable (cnd K F) := by unfold cnd; infer_instance
/-- the code list of a labelled dissection -/
def lw (K : Finset (Fin 9)) (F : Fin 4 → ℕ) : List ℕ := ((List.finRange 9).filter fun j => j ∈ K).map fun j => cd j (lb F (sA j))

theorem ev_diss : ∀ K : Finset (Fin 9), cok K → ∀ a ∈ pm K, ∀ b ∈ pm K, ∀ c ∈ pm K, ∀ d ∈ pm K, cnd K ![a, b, c, d] →
    (∀ j ∈ K, lb ![a, b, c, d] (sB j) = (lb ![a, b, c, d] (sA j))ᶜ) ∧ lw K ![a, b, c, d] ∈ facesL := by decide +kernel

/-- the polygon of a label in a coded face -/
def wf (l : List ℕ) (c : Fin 4) : ℕ :=
  ((pm (l.map pj).toFinset).find? fun m => l.all fun q => if c ∈ pA q then m &&& sA (pj q) == m else m &&& sB (pj q) == m).getD 0

theorem ev_face : ∀ l ∈ facesL, (∀ c, wf l c ∈ pm (l.map pj).toFinset) ∧ cnd (l.map pj).toFinset (wf l) ∧ lw (l.map pj).toFinset (wf l) = l := by decide +kernel

theorem vec4 (F : Fin 4 → ℕ) : ![F 0, F 1, F 2, F 3] = F := by funext i; fin_cases i <;> rfl

theorem diss_code {K : Finset (Fin 9)} (hK : cok K) {F : Fin 4 → ℕ} (h1 : ∀ c, F c ∈ pm K) (h2 : cnd K F) :
    (∀ j ∈ K, lb F (sB j) = (lb F (sA j))ᶜ) ∧ lw K F ∈ facesL := by
  have := ev_diss K hK (F 0) (h1 0) (F 1) (h1 1) (F 2) (h1 2) (F 3) (h1 3)
  rw [vec4] at this
  exact this h2

theorem ldis_iff (K : Finset (Fin 9)) (f : Fin 4 → Finset (ZMod 6)) :
    LDis (K.image dgp) f ↔ cok K ∧ (∀ c, msk (f c) ∈ pm K) ∧ cnd K fun c => msk (f c) := by
  unfold LDis
  have h1 : K.image dgp ⊆ Dgs := by rw [← dgp_all]; exact Finset.image_subset_image (Finset.subset_univ _)
  rw [and_iff_right h1, ← cok_iff]
  refine and_congr_right fun _ => and_congr (forall_congr' fun c => poly_iff K _) ?_
  unfold cnd
  constructor
  · intro h m hm
    have hlt := ((mem_pm K m).1 hm).1
    have h2 := h (ums m) ((poly_iff K _).2 (by rw [msk_ums m hlt]; exact hm))
    rw [h2]
    congr 2
    refine Finset.filter_congr fun c _ => ?_
    constructor
    · intro h3; change msk (f c) = m; rw [h3, msk_ums m hlt]
    · intro h3; rw [← h3, ums_msk]
  · intro h X hX
    have h2 := h (msk X) ((poly_iff K X).1 hX)
    rw [ums_msk] at h2
    rw [h2]
    congr 2
    exact Finset.filter_congr fun c _ => ⟨fun h3 => msk_inj h3, fun h3 => congrArg msk h3⟩

theorem ldd_code (K : Finset (Fin 9)) (f : Fin 4 → Finset (ZMod 6)) (h : ∀ j ∈ K, lb (fun c => msk (f c)) (sB j) = (lb (fun c => msk (f c)) (sA j))ᶜ) :
    ldd (K.image dgp) f = (lw K fun c => msk (f c)).toFinset.image Dc := by
  have e : (lw K fun c => msk (f c)).toFinset = K.image fun j => cd j (lb (fun c => msk (f c)) (sA j)) := by
    ext c; unfold lw; simp
  rw [e]
  unfold ldd
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun j hj => ?_
  dsimp only [Function.comp]
  rw [Dc_cd]
  unfold dgp dg ldg
  rw [Finset.image_insert, Finset.image_singleton]
  have a1 : (Finset.univ.filter fun c => f c ⊆ sd (dgA (pl j)) ((pl j).2 + 3)) = lb (fun c => msk (f c)) (sA j) := by
    unfold lb; exact Finset.filter_congr fun c _ => by rw [msk_sub, sA_eq]
  have a2 : (Finset.univ.filter fun c => f c ⊆ sd (dgB (pl j)) (5 - (pl j).2)) = lb (fun c => msk (f c)) (sB j) := by
    unfold lb; exact Finset.filter_congr fun c _ => by rw [msk_sub, sB_eq]
  rw [a1, a2, h j hj]

/-- a labelled dissection is determined by its labelled diagonals -/
theorem ldd_det (𝒟 : Finset (Finset (Finset (ZMod 6)))) (f : Fin 4 → Finset (ZMod 6)) (𝒟' : Finset (Finset (Finset (ZMod 6)))) (f' : Fin 4 → Finset (ZMod 6)) (h : LDis 𝒟 f) (h' : LDis 𝒟' f') (he : ldd 𝒟 f = ldd 𝒟' f') : 𝒟 = 𝒟' ∧ f = f' := by
  have hfst : ∀ (𝒟 : Finset (Finset (Finset (ZMod 6)))) (f : Fin 4 → Finset (ZMod 6)), (ldd 𝒟 f).image (fun L => L.image Prod.fst) = 𝒟 := by
    intro 𝒟 f
    unfold ldd
    rw [Finset.image_image]
    refine (Finset.image_congr fun d _ => ?_).trans Finset.image_id
    dsimp only [Function.comp, id]
    rw [Finset.image_image]
    exact Finset.image_id
  have hD : 𝒟 = 𝒟' := by rw [← hfst 𝒟 f, he, hfst]
  subst hD
  refine ⟨rfl, funext fun c => ?_⟩
  have hside : ∀ d ∈ 𝒟, ∀ P ∈ d, (f c ⊆ P ↔ f' c ⊆ P) := by
    intro d hd P hP
    have h1 : (d.image fun P => (P, Finset.univ.filter fun c => f c ⊆ P)) ∈ ldd 𝒟 f' := by rw [← he]; exact Finset.mem_image_of_mem _ hd
    obtain ⟨d', _, h2⟩ := Finset.mem_image.1 h1
    have h3 : (P, Finset.univ.filter fun c => f c ⊆ P) ∈ d'.image fun P => (P, Finset.univ.filter fun c => f' c ⊆ P) := by
      rw [h2]; exact Finset.mem_image_of_mem (fun P => (P, Finset.univ.filter fun c => f c ⊆ P)) hP
    obtain ⟨P', _, h4⟩ := Finset.mem_image.1 h3
    obtain ⟨rfl, h5⟩ := Prod.mk.inj h4
    have h6 := Finset.ext_iff.1 h5 c
    simpa using h6.symm
  have hu : ∀ d ∈ 𝒟, ∃ P ∈ d, f c ∪ f' c ⊆ P := by
    intro d hd
    obtain ⟨P, hP, h1⟩ := (h.2.2.1 c).1 d hd
    exact ⟨P, hP, Finset.union_subset h1 ((hside d hd P hP).1 h1)⟩
  exact ((h.2.2.1 c).2 _ Finset.subset_union_left hu).symm.trans ((h'.2.2.1 c).2 _ Finset.subset_union_right hu)

section Sys

variable {cs : CoxeterSystem (CoxeterMatrix.A 3) S4} {χ : Bicolouring cs} (h3 : IsA3 cs χ) {V : ℤ × Fin 3 → (Fin 3 →₀ ℝ) → FussVtx (Fin 3)} (hV : VS (χ := χ) V)
include h3 hV

theorem cl_eq {x : ℤ × Fin 3} (hx : IsPl χ x) {A : Finset (Fin 4)} (hA : A.card = (x.2 : ℕ) + 1) (v : FussVtx (Fin 3)) : IsCl χ v x A ↔ v = V x (eA A) := by
  have h1 := hV.ray x hx A hA
  have h2 : ray χ 1 false (V x (eA A)) = rotL (Fin 3) (Real.pi * (x.1 : ℝ) / 6) (eA A, 0) := by
    rw [h1.2 false]; simp
  constructor
  · rintro ⟨hv, h⟩
    have U := FUSSRAY.unitProof_FUSSRAY (Fin 3) S4 (CoxeterMatrix.A 3) cs (irr h3) χ 1 le_rfl
    exact ((U.2.1 v hv false).2 _ h1.1 false 1 one_pos (by rw [one_smul, h, h2])).2
  · rintro rfl; exact ⟨h1.1, h2⟩

end Sys

theorem prove_model : MODEL := by
  classical
  intro cs χ h3
  obtain ⟨V, hV⟩ := ex_VS h3
  let D : FussVtx (Fin 3) → Finset (Finset (ZMod 6) × Finset (Fin 4)) := fun v => if h : ∃ c ∈ validL, v = ph V c then Dc h.choose else ∅
  have hD : ∀ c ∈ validL, D (ph V c) = Dc c := by
    intro c hc
    have h : ∃ c' ∈ validL, ph V c = ph V c' := ⟨c, hc, rfl⟩
    have e : D (ph V c) = Dc h.choose := dite_eq_left h
    exact e.trans (congrArg Dc (ph_inj h3 hV hc h.choose_spec.1 h.choose_spec.2).symm)
  have hDx : ∀ x : ℤ × Fin 3, IsPl χ x → ∀ A : Finset (Fin 4), A.card = (x.2 : ℕ) + 1 → D (V x (eA A)) = ldg x A := by
    intro x hx A hA
    obtain ⟨j, A', hA', h1⟩ := hV.sur _ (hV.ray x hx A hA).1
    obtain ⟨k, h2, h4⟩ := (hV.eqv x _ hx (pl_P h3 j) A A' hA hA').1 h1
    rw [h1, ← ph_cd h3 hV, hD _ (cd_valid j A' hA'), Dc_cd, h2, h4, ldg_shift]
  have hL : ∀ l ∈ facesL, (Im V l).image D = l.toFinset.image Dc := by
    intro l hl
    unfold Im
    rw [Finset.image_image]
    exact Finset.image_congr fun c hc => hD c ((faces_valid l hl).1 c (List.mem_toFinset.1 (Finset.mem_coe.1 hc)))
  refine ⟨D, fun x hx A hA => ⟨⟨_, (cl_eq h3 hV hx hA _).2 rfl⟩, fun v hv => ?_⟩, fun v hv => ?_, ⟨?_, ?_, ?_⟩, fun F => ⟨?_, ?_⟩, ldd_det, fun v hv w => ?_⟩
  · rw [(cl_eq h3 hV hx hA v).1 hv]; exact hDx x hx A hA
  · obtain ⟨j, A, hA, rfl⟩ := hV.sur v hv
    have hw : ∀ j, 0 ≤ (pl j).1 ∧ (pl j).1 ≤ 5 := by decide
    exact ⟨pl j, A, pl_P h3 j, (hw j).1, (hw j).2, hA, (cl_eq h3 hV (pl_P h3 j) hA _).2 rfl⟩
  · intro v hv
    obtain ⟨j, A, hA, rfl⟩ := hV.sur v (Finset.mem_coe.1 hv)
    exact ⟨pl j, A, pl_P h3 j, hA, hDx _ (pl_P h3 j) A hA⟩
  · intro v hv v' hv' h
    obtain ⟨c, hc, rfl⟩ := ph_sur h3 hV (Finset.mem_coe.1 hv)
    obtain ⟨c', hc', rfl⟩ := ph_sur h3 hV (Finset.mem_coe.1 hv')
    rw [hD c hc, hD c' hc'] at h
    rw [Dc_inj c hc c' hc' h]
  · rintro L ⟨x, A, hx, hA, rfl⟩
    exact ⟨V x (eA A), Finset.mem_coe.2 (hV.ray x hx A hA).1, hDx x hx A hA⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (face_list h3 hV f).1 hf
    obtain ⟨a1, a2, a3⟩ := ev_face l hl
    have hK := (ls_sur l hl).1
    have e : (fun c => msk (ums (wf l c))) = wf l := funext fun c => msk_ums _ ((mem_pm _ _).1 (a1 c)).1
    refine ⟨(l.map pj).toFinset.image dgp, fun c => ums (wf l c), (ldis_iff _ _).2 ⟨hK, fun c => ?_, ?_⟩, ?_⟩
    · rw [congrFun e c]; exact a1 c
    · rw [e]; exact a2
    · rw [hL l hl, ldd_code _ _ (by rw [e]; exact (diss_code hK a1 a2).1), e, a3]
  · rintro ⟨𝒟, f, h, rfl⟩
    obtain ⟨K, rfl⟩ : ∃ K : Finset (Fin 9), 𝒟 = K.image dgp := by
      have h1 := h.1
      rw [← dgp_all] at h1
      obtain ⟨K, _, hK⟩ := Finset.subset_image_iff.1 h1
      exact ⟨K, hK.symm⟩
    obtain ⟨hK, h1, h2⟩ := (ldis_iff K f).1 h
    obtain ⟨h4, h5⟩ := diss_code hK h1 h2
    exact ⟨Im V _, (face_list h3 hV _).2 ⟨_, h5, rfl⟩, by rw [hL _ h5, ldd_code K f h4]⟩
  · obtain ⟨c, hc, rfl⟩ := ph_sur h3 hV hv
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨a, b⟩ := hRn h3 hV 5 w c hc
      rw [thP_eq h3 1 w 5 (by norm_num), a, hD _ b, hD c hc, Dc_R w c hc]
    · rw [hS1 h3 hV w c hc, hD _ (cS_valid _ (cW_valid w c hc)), hD c hc, Dc_S1 w c hc]
    · rw [hS2 h3 hV w c hc, hD _ (cR_valid _ (cS_valid _ (cW_valid w c hc))), hD c hc, Dc_S2 w c hc]

end EXA3

namespace EXA3

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "S4" => Equiv.Perm (Fin 4)

/-! ### The edges of `K_2` for each pair of neighbour orbits -/

/-- the five orbits as sets of places of the window -/
def O9 : Fin 5 → Finset (Fin 9) := ![{8}, {7}, {1, 5}, {3}, {2, 4}]
theorem O9_eq : ∀ a, (O9 a).image dgp = O5 a := by decide +kernel
theorem O9_un (a : Fin 5) : (O9 a ∪ O9 (a + 1)).image dgp = O5 a ∪ O5 (a + 1) := by rw [Finset.image_union, O9_eq, O9_eq]

/-- the number of the edges over a set `S` of places -/
def cntS (τ : ℕ → ℕ) (S : Finset (Fin 9)) : ℕ := (facesL.filter fun l => (invL τ l && decide (orL τ l = 2)) && decide ((l.map pj).toFinset = S)).length

theorem ev_cyc : ∀ a b : Fin 5, a ≠ b → ((∀ d ∈ O5 a, ∀ d' ∈ O5 b, NC d d') ↔ b = a + 1 ∨ a = b + 1) := by unfold NC; decide +kernel
theorem ev_pair : ∀ w : S4, ∀ l ∈ facesL, (invL (fun c => cR (cS (cW w c))) l && decide (orL (fun c => cR (cS (cW w c))) l = 2)) = true →
    ∃ a : Fin 5, (l.map pj).toFinset = O9 a ∪ O9 (a + 1) := by decide +kernel
theorem ev_split : ∀ w : S4, ∀ a : Fin 5, cntS (fun c => cR (cS (cW w c))) (O9 a ∪ O9 (a + 1)) =
    ![n1 w * (n1 w - 1), n1 w * n2 w, if n2 w = 4 then 2 * nq2 w else 0, if n2 w = 4 then 2 * nq2 w else 0, n1 w * n2 w] a := by decide +kernel

theorem dg_ldg (x : ℤ × Fin 3) (A : Finset (Fin 4)) : dg x = (ldg x A).image Prod.fst := by
  unfold dg ldg; rw [Finset.image_insert, Finset.image_singleton]

section Sys

variable {cs : CoxeterSystem (CoxeterMatrix.A 3) S4} {χ : Bicolouring cs} (h3 : IsA3 cs χ) {V : ℤ × Fin 3 → (Fin 3 →₀ ℝ) → FussVtx (Fin 3)} (hV : VS (χ := χ) V)
include h3 hV

/-- the diagonal of the vertex of a code, for each lift -/
theorem dg_code {c : ℕ} (hc : c ∈ validL) (d : Finset (Finset (ZMod 6))) :
    (∃ (x : ℤ × Fin 3) (A : Finset (Fin 4)), IsPl χ x ∧ A.card = (x.2 : ℕ) + 1 ∧ IsCl χ (ph V c) x A ∧ d = dg x) ↔ d = dgp (pj c) := by
  constructor
  · rintro ⟨x, A, hx, hA, hcl, rfl⟩
    have h1 : V x (eA A) = V (pl (pj c)) (eA (pA c)) := ((cl_eq h3 hV hx hA _).1 hcl).symm
    obtain ⟨k, h2, h4⟩ := (hV.eqv x _ hx (pl_P h3 _) A _ hA (valid_card c hc)).1 h1
    have h5 := ldg_shift x k A
    unfold dgp
    rw [dg_ldg x A, dg_ldg (pl (pj c)) (pA c), h2, h4, h5]
  · rintro rfl
    exact ⟨pl (pj c), pA c, pl_P h3 _, valid_card c hc, (cl_eq h3 hV (pl_P h3 _) (valid_card c hc) _).2 rfl, rfl⟩

/-- the diagonals of a set of orbits are those of the list of its union -/
theorem dgF_list {F : Finset (AtomOf (FussVtx (Fin 3)))} {l : List ℕ} (hl : l ∈ facesL) (h : F.biUnion AtomOf.val = Im V l) :
    dgF χ F = ↑(((l.map pj).toFinset).image dgp) := by
  have a1 := (faces_valid l hl).1
  ext d
  rw [Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨o, ho, v, hv, hx⟩
    have h1 : v ∈ Im V l := by rw [← h]; exact Finset.mem_biUnion.2 ⟨o, ho, hv⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h1
    have hc' := List.mem_toFinset.1 hc
    exact ⟨pj c, List.mem_toFinset.2 (List.mem_map_of_mem hc'), ((dg_code h3 hV (a1 c hc') d).1 hx).symm⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    have h1 : ph V c ∈ F.biUnion AtomOf.val := by rw [h]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 hc)
    obtain ⟨o, ho, hv⟩ := Finset.mem_biUnion.1 h1
    exact ⟨o, ho, _, hv, (dg_code h3 hV (a1 c hc) _).2 rfl⟩

theorem dgF_iff {F : Finset (AtomOf (FussVtx (Fin 3)))} {l : List ℕ} (hl : l ∈ facesL) (h : F.biUnion AtomOf.val = Im V l) (S : Finset (Fin 9)) :
    dgF χ F = ↑(S.image dgp) ↔ (l.map pj).toFinset = S := by
  rw [dgF_list h3 hV hl h, Finset.coe_inj]
  exact (Finset.image_injective dgp_inj).eq_iff

/-- the kept lists with two orbits correspond to the edges -/
theorem edge_list {T : FussVtx (Fin 3) → FussVtx (Fin 3)} {τ : ℕ → ℕ} (hT : ∀ c ∈ validL, T (ph V c) = ph V (τ c)) (hτ : ∀ c ∈ validL, τ c ∈ validL) {F : Finset (AtomOf (FussVtx (Fin 3)))}
    (hF : F ∈ orbitS (cpfL cs χ 1) {T}) (h2 : F.card = 2) : ∃ l ∈ facesL, F.biUnion AtomOf.val = Im V l ∧ (invL τ l && decide (orL τ l = 2)) = true := by
  obtain ⟨h4, h5, h6⟩ := (orbit_faces (T := T) (isC h3) 2).mapsTo ⟨hF, h2⟩
  dsimp only at h4 h5 h6
  obtain ⟨l, hl, h⟩ := (face_list h3 hV _).1 h4
  rw [h] at h5 h6
  obtain ⟨a, b⟩ := kept h3 hV hT hτ hl
  refine ⟨l, hl, h, ?_⟩
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨a.1 h5, (b h5).symm.trans h6⟩

theorem count_edges {T : FussVtx (Fin 3) → FussVtx (Fin 3)} {τ : ℕ → ℕ} (hT : ∀ c ∈ validL, T (ph V c) = ph V (τ c)) (hτ : ∀ c ∈ validL, τ c ∈ validL) (S : Finset (Fin 9)) :
    {F | F ∈ orbitS (cpfL cs χ 1) {T} ∧ F.card = 2 ∧ dgF χ F = ↑(S.image dgp)}.ncard = cntS τ S := by
  classical
  have h1 := orbit_faces (T := T) (isC h3) 2
  have e2 : cntS τ S = {l | l ∈ facesL ∧ ((invL τ l && decide (orL τ l = 2)) && decide ((l.map pj).toFinset = S)) = true}.ncard := by
    unfold cntS
    rw [← List.toFinset_card_of_nodup (faces_nodup.filter _), ← Set.ncard_coe_finset]
    congr 1; ext l; simp
  have c1 : (fun A : Finset (AtomOf (FussVtx (Fin 3))) => A.biUnion AtomOf.val) '' {F | F ∈ orbitS (cpfL cs χ 1) {T} ∧ F.card = 2 ∧ dgF χ F = ↑(S.image dgp)} =
      Im V '' {l | l ∈ facesL ∧ ((invL τ l && decide (orL τ l = 2)) && decide ((l.map pj).toFinset = S)) = true} := by
    ext t
    constructor
    · rintro ⟨F, ⟨hF, h2, h4⟩, rfl⟩
      obtain ⟨l, hl, h, h5⟩ := edge_list h3 hV hT hτ hF h2
      refine ⟨l, ⟨hl, ?_⟩, h.symm⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h5, (dgF_iff h3 hV hl h S).1 h4⟩
    · rintro ⟨l, ⟨hl, h⟩, rfl⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨a, b⟩ := kept h3 hV hT hτ hl
      have h4 := a.2 h.1.1
      obtain ⟨F, ⟨hF, h2⟩, h5⟩ := h1.surjOn ⟨(face_list h3 hV _).2 ⟨l, hl, rfl⟩, h4, (b h4).trans h.1.2⟩
      exact ⟨F, ⟨hF, h2, (dgF_iff h3 hV hl h5 S).2 h.2⟩, h5⟩
  have i1 : Set.InjOn (fun A : Finset (AtomOf (FussVtx (Fin 3))) => A.biUnion AtomOf.val) {F | F ∈ orbitS (cpfL cs χ 1) {T} ∧ F.card = 2 ∧ dgF χ F = ↑(S.image dgp)} :=
    fun F hF G hG h => h1.injOn ⟨hF.1, hF.2.1⟩ ⟨hG.1, hG.2.1⟩ h
  have i2 : Set.InjOn (Im V) {l | l ∈ facesL ∧ ((invL τ l && decide (orL τ l = 2)) && decide ((l.map pj).toFinset = S)) = true} := fun l hl l' hl' h => Im_inj h3 hV hl.1 hl'.1 h
  rw [e2, ← i1.ncard_image, c1, i2.ncard_image]

theorem prove_edges (w : S4) : EDGES χ w := by
  have hT := hS2 h3 hV w
  have hτ : ∀ c ∈ validL, cR (cS (cW w c)) ∈ validL := fun c hc => cR_valid _ (cS_valid _ (cW_valid w c hc))
  refine ⟨ev_cyc, fun F hF h2 => ?_, fun a => ?_⟩
  · obtain ⟨l, hl, h, h5⟩ := edge_list h3 hV (T := fun v => S12 χ 1 true (fuAct cs w v)) hT hτ hF h2
    obtain ⟨a, ha⟩ := ev_pair w l hl h5
    exact ⟨a, by rw [← O9_un]; exact (dgF_iff h3 hV hl h _).2 ha⟩
  · rw [← ev_split w a, ← O9_un]
    exact count_edges h3 hV (T := fun v => S12 χ 1 true (fuAct cs w v)) hT hτ _

end Sys

theorem prove_facenumbers : FACENUMBERS := by
  intro cs χ h3 w
  obtain ⟨V, hV⟩ := ex_VS h3
  have k1 : HasF (KS χ false w) _ := hasF_of h3 hV (hS1 h3 hV w) (fun c hc => cS_valid _ (cW_valid w c hc)) (ev_S1 w)
  have k2 : HasF (KS χ true w) _ := hasF_of h3 hV (hS2 h3 hV w) (fun c hc => cR_valid _ (cS_valid _ (cW_valid w c hc))) (ev_S2 w)
  refine ⟨whole h3 hV, ?_, k1, ?_, k2, prove_edges h3 hV w, fun j => ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_, fun hj => ?_⟩⟩
  · rw [← fm_K1]; exact k1
  · rw [← fm_K2]; exact k2
  · have h := KR_F h3 hV j w 0 (by omega) (ev_R0 w)
    exact ⟨h, (hasF_card h).trans (fm_R0 w)⟩
  · have h := KR_F h3 hV j w 3 (by omega) (ev_R3 w)
    exact ⟨h, (hasF_card h).trans (fm_R3 w)⟩
  · rcases hj with hj | hj
    · exact KR_F h3 hV j w 4 (by omega) (ev_R4 w)
    · exact KR_F h3 hV j w 2 (by omega) (ev_R2 w)
  · rcases hj with hj | hj
    · exact hasF_zero (KR_F h3 hV j w 5 (by omega) (ev_R5 w))
    · exact hasF_zero (KR_F h3 hV j w 1 (by omega) (ev_R1 w))

end EXA3

namespace EXA3

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "S4" => Equiv.Perm (Fin 4)

/-! ### The clusters -/

theorem cmp_iff {cs : CoxeterSystem (CoxeterMatrix.A 3) S4} {χ : Bicolouring cs} (h3 : IsA3 cs χ) (C : Finset (ℤ × Fin 3)) : Cmp χ 1 0 C ↔ ∃ K : Finset (Fin 9), cok K ∧ C = K.image pl := by
  classical
  have ho := ord h3
  constructor
  · intro hC
    have hKC : C = (Finset.univ.filter fun j => pl j ∈ C).image pl := by
      ext x
      rw [Finset.mem_image]
      constructor
      · intro hx
        obtain ⟨hP, h0', h1'⟩ := hC.1 x hx
        obtain ⟨j, rfl⟩ := pl_sur h3 hP h0' (by rw [ho] at h1'; push_cast at h1'; omega)
        exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact (Finset.mem_filter.1 hj).2
    refine ⟨_, fun j hj k hk hne hle => ?_, hKC⟩
    exact (pair_pl h3 j k).1 (hC.2 _ (Finset.mem_filter.1 hj).2 _ (Finset.mem_filter.1 hk).2 (fun h => hne (pl_inj h)) hle)
  · rintro ⟨K, hK, rfl⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨pl_P h3 j, by rw [ho]; exact (by decide : ∀ j, 0 ≤ (pl j).1 ∧ (pl j).1 ≤ 0 + ((1 : ℕ) : ℤ) * ((4 : ℕ) : ℤ) + 1) j⟩
    · intro x hx y hy hne hle
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      exact (pair_pl h3 j k).2 (hK j hj k hk (fun h => hne (by rw [h])) hle)

theorem ev_14 : (Finset.univ.filter fun K : Finset (Fin 9) => cok K ∧ K.card = 3).card = 14 := by decide +kernel
theorem ev_21 : (Finset.univ.filter fun K : Finset (Fin 9) => cok K ∧ K.card = 2).card = 21 := by decide +kernel
theorem cmp_card {cs : CoxeterSystem (CoxeterMatrix.A 3) S4} {χ : Bicolouring cs} (h3 : IsA3 cs χ) (n : ℕ) :
    {C | Cmp χ 1 0 C ∧ C.card = n}.ncard = (Finset.univ.filter fun K : Finset (Fin 9) => cok K ∧ K.card = n).card := by
  have e : {C | Cmp χ 1 0 C ∧ C.card = n} = (((Finset.univ.filter fun K : Finset (Fin 9) => cok K ∧ K.card = n).image fun K => K.image pl : Finset (Finset (ℤ × Fin 3))) : Set (Finset (ℤ × Fin 3))) := by
    ext C
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨K, hK, rfl⟩ := (cmp_iff h3 C).1 h1
      rw [Finset.card_image_of_injective _ pl_inj] at h2
      exact ⟨K, Finset.mem_filter.2 ⟨Finset.mem_univ _, hK, h2⟩, rfl⟩
    · rintro ⟨K, hK, rfl⟩
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hK
      exact ⟨(cmp_iff h3 _).2 ⟨K, h1, rfl⟩, by rw [Finset.card_image_of_injective _ pl_inj, h2]⟩
  rw [e, Set.ncard_coe_finset, Finset.card_image_of_injective _ (Finset.image_injective pl_inj)]
theorem ev_ext : ∀ K : Finset (Fin 9), cok K → K.card ≤ 3 ∧ ∃ K', K ⊆ K' ∧ cok K' ∧ K'.card = 3 := by decide +kernel
theorem ev_T : (Finset.univ.filter fun K : Finset (Fin 9) => cok K ∧ K.card = 3).image (fun K => K.image dgp) =
    rots {dg (0, 1), dg (1, 0), dg (1, 2)} ∪ rots {dg (1, 0), dg (1, 2), dg (2, 1)} ∪ rots {dg (1, 0), dg (2, 1), dg (3, 2)} ∪ rots {dg (1, 0), dg (3, 2), dg (5, 0)} := by decide +kernel

theorem ev_9 : Dgs.card = 9 := by decide +kernel
theorem ev_r1 : (rots {dg (0, 1), dg (1, 0), dg (1, 2)}).card = 3 := by decide +kernel
theorem ev_r2 : (rots {dg (1, 0), dg (1, 2), dg (2, 1)}).card = 3 := by decide +kernel
theorem ev_r3 : (rots {dg (1, 0), dg (2, 1), dg (3, 2)}).card = 6 := by decide +kernel
theorem ev_r4 : (rots {dg (1, 0), dg (3, 2), dg (5, 0)}).card = 2 := by decide +kernel
theorem ev_first : ldd {dg (0, 1), dg (1, 0), dg (1, 2)} ![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] = {ldg (0, 1) {0, 1}, ldg (1, 0) {0}, ldg (1, 2) {0, 1, 2}} := by decide +kernel
theorem ev_e : ({dg (0, 1), dg (1, 0), dg (1, 2)} : Finset (Finset (Finset (ZMod 6)))) = ({0, 1, 2} : Finset (Fin 9)).image dgp := by decide +kernel

theorem prove_clusters : CLUSTERS := by
  refine ⟨ev_9, fun cs χ h3 => ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨(Finset.univ.filter fun K : Finset (Fin 9) => cok K ∧ K.card = 3).image (fun K => K.image dgp), fun 𝒟 => ⟨?_, ?_⟩, ?_, ?_⟩, ev_r1, ev_r2, ev_r3, ev_r4, ?_, ev_first⟩
  · rintro x ⟨hx, h0, h1⟩
    obtain ⟨j, rfl⟩ := pl_sur h3 hx h0 h1
    rw [← dgp_all]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem dgp (Finset.mem_univ j))
  · rintro x ⟨hx, h0, h1⟩ y ⟨hy, h0', h1'⟩ h
    obtain ⟨j, rfl⟩ := pl_sur h3 hx h0 h1
    obtain ⟨k, rfl⟩ := pl_sur h3 hy h0' h1'
    rw [dgp_inj h]
  · intro d hd
    rw [← dgp_all] at hd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hd)
    have hw : ∀ j, 0 ≤ (pl j).1 ∧ (pl j).1 ≤ 5 := by decide
    exact ⟨pl j, ⟨pl_P h3 j, (hw j).1, (hw j).2⟩, rfl⟩
  · exact (cmp_iff h3 _).2 ⟨{0, 1, 2}, by decide +kernel, by decide⟩
  · exact (cmp_iff h3 _).2 ⟨{1, 2, 3}, by decide +kernel, by decide⟩
  · exact (cmp_iff h3 _).2 ⟨{1, 3, 5}, by decide +kernel, by decide⟩
  · exact (cmp_iff h3 _).2 ⟨{1, 5, 7}, by decide +kernel, by decide⟩
  · rw [cmp_card h3, ev_21]
  · rw [cmp_card h3, ev_14]
  · intro C hC
    obtain ⟨K, hK, rfl⟩ := (cmp_iff h3 C).1 hC
    obtain ⟨-, K', h1, h2, h4⟩ := ev_ext K hK
    exact ⟨K'.image pl, Finset.image_subset_image h1, (cmp_iff h3 _).2 ⟨K', h2, rfl⟩, (Finset.card_image_of_injective K' pl_inj).trans h4⟩
  · intro C hC
    obtain ⟨K, hK, rfl⟩ := (cmp_iff h3 C).1 hC
    rw [Finset.card_image_of_injective _ pl_inj]; exact (ev_ext K hK).1
  · intro h
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hK
    exact ⟨by rw [← dgp_all]; exact Finset.image_subset_image (Finset.subset_univ _), (cok_iff K).1 h1, by rw [Finset.card_image_of_injective _ dgp_inj, h2]⟩
  · rintro ⟨h1, h2, h4⟩
    rw [← dgp_all] at h1
    obtain ⟨K, _, rfl⟩ := Finset.subset_image_iff.1 h1
    rw [Finset.card_image_of_injective _ dgp_inj] at h4
    exact Finset.mem_image_of_mem (fun K : Finset (Fin 9) => K.image dgp) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (cok_iff K).2 h2, h4⟩)
  · rw [Finset.card_image_of_injective _ (Finset.image_injective dgp_inj), ev_14]
  · convert ev_T
  · rw [ev_e]
    exact (ldis_iff _ _).2 ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem unitProof_EXA3 : UNIT_EXA3 := ⟨prove_bridge, prove_vectors, prove_model, prove_clusters, prove_classes, prove_facenumbers, prove_dimensions, prove_cube⟩

end EXA3
