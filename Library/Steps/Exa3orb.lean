/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Exa3
public import Library.Steps.Fangapbx

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace EXA3ORB
open EXA3

/-- `NC` is decidable, by its definition (needed to filter finite sets by it) -/
instance decNC (d d' : Finset (Finset (ZMod 6))) : Decidable (NC d d') := inferInstanceAs (Decidable (∃ P ∈ d, ∃ P' ∈ d', P ⊆ P'))

/-- the diagonals `d` and `d'` cross -/
def Cr (d d' : Finset (Finset (ZMod 6))) : Prop := ¬ NC d d'

/-- the image of a diagonal under a map `σ` of the corners -/
def im (σ : ZMod 6 → ZMod 6) (d : Finset (Finset (ZMod 6))) : Finset (Finset (ZMod 6)) := d.image fun P => P.image σ

/-- the orbit of a diagonal under `σ`, for the maps `σ` of the hexagon, which have `σ⁶ = 1` -/
def orb (σ : ZMod 6 → ZMod 6) (d : Finset (Finset (ZMod 6))) : Finset (Finset (Finset (ZMod 6))) := (Finset.range 6).image fun n => (im σ)^[n] d

/-- the orbits of `σ` on the nine diagonals whose diagonals do not cross -/
def good (σ : ZMod 6 → ZMod 6) : Finset (Finset (Finset (Finset (ZMod 6)))) := (Dgs.image (orb σ)).filter fun o => ∀ d ∈ o, ∀ d' ∈ o, d ∈ Dgs ∧ NC d d'

/-- `σ` keeps the diagonal `d` and each of its two sides -/
def KeepsSides (σ : ZMod 6 → ZMod 6) (d : Finset (Finset (ZMod 6))) : Prop := im σ d = d ∧ ∀ P ∈ d, P.image σ = P

/-- `σ` keeps the diagonal `d` and exchanges its two sides -/
def SwapsSides (σ : ZMod 6 → ZMod 6) (d : Finset (Finset (ZMod 6))) : Prop := im σ d = d ∧ ∀ P ∈ d, ∀ P' ∈ d, P ≠ P' → P.image σ = P' ∧ P'.image σ = P

/-- `σ` exchanges the diagonals `d` and `d'` -/
def Exch (σ : ZMod 6 → ZMod 6) (d d' : Finset (Finset (ZMod 6))) : Prop := d ≠ d' ∧ im σ d = d' ∧ im σ d' = d

/-- Two diagonals cross if and only if they have no common end and the ends of the second are on different sides of the first. -/
def DIAGS : Prop :=
  Dgs = {dE 0 2, dE 1 3, dE 2 4, dE 3 5, dE 4 0, dE 5 1, dE 0 3, dE 1 4, dE 2 5} ∧ (∀ a b, dE a b = dE b a) ∧
  ∀ a b c e : ZMod 6, dE a b ∈ Dgs → dE c e ∈ Dgs → (Cr (dE a b) (dE c e) ↔ c ≠ a ∧ c ≠ b ∧ e ≠ a ∧ e ≠ b ∧ ∀ P ∈ dE a b, ¬ (c ∈ P ∧ e ∈ P))

/-- **THE MAP `k ↦ 1 - k`.** It keeps `{2,5}` and its two sides and exchanges `{0,4}` and `{1,3}`, which do not cross; every other diagonal crosses its image; `{2,5}` crosses `{0,4}` and `{1,3}`.
The orbits of diagonals that do not cross are `{2,5}` and `{0,4} {1,3}`.

Source: Example 13.6 of the paper on the doubled fan, type A_3.

Hand proof: The map k -> 1-k gives a table on the nine diagonals: {2,5} goes to itself with its two
sides, {0,4} and {1,3} are exchanged, and {0,2} and {1,5}, {2,4} and {3,5}, {0,3} and {1,4} are
exchanged. The test on the sides says that {0,4} and {1,3} do not cross, that each of the other six
diagonals crosses its image, and that {2,5} crosses {0,4} and {1,3}. So the orbits without a
crossing are {2,5} and {0,4} {1,3}. All tables are finite and are checked entry by entry.

Fidelity: The statement is about the hexagon and its diagonals and labellings, not about CPF(W); the
model of CPF(W) by labelled dissections is not part of it. The content is that of the example. -/
def REFL1 : Prop :=
  KeepsSides (fun k => 1 - k) (dE 2 5) ∧ Exch (fun k => 1 - k) (dE 0 4) (dE 1 3) ∧ NC (dE 0 4) (dE 1 3) ∧
  (∀ d ∈ Dgs, d ≠ dE 2 5 → d ≠ dE 0 4 → d ≠ dE 1 3 → Cr d (im (fun k => 1 - k) d)) ∧ Cr (dE 2 5) (dE 0 4) ∧ Cr (dE 2 5) (dE 1 3) ∧
  good (fun k => 1 - k) = {{dE 2 5}, {dE 0 4, dE 1 3}}

/-- **THE MAP `k ↦ -k`.** It keeps `{1,5}` and `{2,4}` and their sides, in particular the triangles `{5,0,1}` and `{2,3,4}` that they cut off; it keeps `{0,3}` and exchanges its two sides; it exchanges
`{0,2}` with `{0,4}` and `{1,3}` with `{3,5}`, and these do not cross; it exchanges `{1,4}` and `{2,5}`, and these cross. `{2,4}`; `{0,2} {0,4}`; `{0,3}`; `{1,3} {3,5}`;

Source: Example 13.6 of the paper on the doubled fan, type A_3.

Hand proof: The map k -> -k keeps {1,5}, {2,4} and {0,3}; the sides of the first two are kept and
those of {0,3} are exchanged. It exchanges {0,2} with {0,4}, {1,3} with {3,5} and {1,4} with {2,5}.
By the test on the sides the first two pairs do not cross and the last one does. So the orbits
without a crossing are the five sets of the statement. All tables are finite and are checked entry
by entry.

Fidelity: The statement is about the hexagon and its diagonals and labellings, not about CPF(W); the
model of CPF(W) by labelled dissections is not part of it. The content is that of the example. -/
def REFL2 : Prop :=
  KeepsSides (fun k => -k) (dE 1 5) ∧ KeepsSides (fun k => -k) (dE 2 4) ∧ ({5, 0, 1} : Finset (ZMod 6)) ∈ dE 1 5 ∧ ({2, 3, 4} : Finset (ZMod 6)) ∈ dE 2 4 ∧
  SwapsSides (fun k => -k) (dE 0 3) ∧ Exch (fun k => -k) (dE 0 2) (dE 0 4) ∧ NC (dE 0 2) (dE 0 4) ∧ Exch (fun k => -k) (dE 1 3) (dE 3 5) ∧ NC (dE 1 3) (dE 3 5) ∧
  Exch (fun k => -k) (dE 1 4) (dE 2 5) ∧ Cr (dE 1 4) (dE 2 5) ∧
  good (fun k => -k) = Finset.univ.image O5

/-- **`j = ±1`:** each diagonal crosses its image, so there is no orbit of diagonals that do not cross.

Source: Example 13.6 of the paper on the doubled fan, type A_3.

Hand proof: For j = 1 and j = -1 the table of the map k -> k+j on the nine diagonals shows that each
diagonal crosses its image. An orbit contains a diagonal and its image, so no orbit is free of
crossings. All tables are finite and are checked entry by entry.

Fidelity: The statement is about the hexagon and its diagonals and labellings, not about CPF(W); the
model of CPF(W) by labelled dissections is not part of it. The content is that of the example. -/
def ROT1 : Prop :=
  ∀ j : ZMod 6, j = 1 ∨ j = -1 → (∀ d ∈ Dgs, Cr d (im (fun k => k + j) d)) ∧ good (fun k => k + j) = ∅

/-- the two orbits for `j = ±2`: `{0,2} {2,4} {4,0}` and `{1,3} {3,5} {5,1}` -/
def T0 : Finset (Finset (Finset (ZMod 6))) := {dE 0 2, dE 2 4, dE 4 0}
def T1 : Finset (Finset (Finset (ZMod 6))) := {dE 1 3, dE 3 5, dE 5 1}

/-- **`j = ±2`.** (1) Each diagonal `{k, k+3}` crosses its image. `{0,2}` and `{3,5}` do not cross. (4) What is true: each diagonal of the one orbit crosses exactly two diagonals of the other orbit, so no set of diagonals that do not cross contains
both orbits.

Source: Example 13.6 of the paper on the doubled fan, type A_3.

Hand proof: For j = 2 and j = -2 the table of the map k -> k+j shows that each {k,k+3} crosses its
image, and that the other six diagonals form the two orbits {0,2} {2,4} {4,0} and {1,3} {3,5} {5,1},
each without a crossing. The diagonal {0,2} does not cross {3,5}, but it crosses {1,3}. So a set
without crossings does not contain both orbits. The table also shows that each diagonal of one orbit
crosses exactly two of the other. All tables are finite and are checked entry by entry.

Fidelity: The statement is about the hexagon and its diagonals and labellings, not about CPF(W); the
model of CPF(W) by labelled dissections is not part of it. The clause that the two orbits are not in
one face replaces the stronger statement that all their diagonals cross, which is false. -/
def ROT2 : Prop :=
  (∀ j : ZMod 6, j = 2 ∨ j = -2 → (∀ k, dE k (k + 3) ∈ Dgs ∧ Cr (dE k (k + 3)) (im (fun x => x + j) (dE k (k + 3)))) ∧
    (∀ d ∈ T0, orb (fun x => x + j) d = T0) ∧ (∀ d ∈ T1, orb (fun x => x + j) d = T1) ∧ good (fun x => x + j) = {T0, T1}) ∧
  (∀ d ∈ Dgs, (∀ k, d ≠ dE k (k + 3)) ↔ d ∈ T0 ∨ d ∈ T1) ∧ T0.card = 3 ∧ T1.card = 3 ∧ Disjoint T0 T1 ∧
  (¬ ∀ d ∈ T0, ∀ d' ∈ T1, Cr d d') ∧ (dE 0 2 ∈ T0 ∧ dE 3 5 ∈ T1 ∧ NC (dE 0 2) (dE 3 5)) ∧
  (∀ d ∈ T0, (T1.filter fun d' => ¬ NC d d').card = 2) ∧ (∀ d' ∈ T1, (T0.filter fun d => ¬ NC d' d).card = 2) ∧
  ∀ 𝒟 : Finset (Finset (Finset (ZMod 6))), (∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, NC d d') → ¬ (T0 ⊆ 𝒟 ∧ T1 ⊆ 𝒟)

/-- the pair `{k, k+2} {k+3, k+5}` of the print -/
def Pr (k : ZMod 6) : Finset (Finset (Finset (ZMod 6))) := {dE k (k + 2), dE (k + 3) (k + 5)}

/-- **`j = 3`.** (1) There are three diagonals `{k, k+3}`; their sides are exchanged; two different ones cross. (2) There are three pairs `Pr k`; the two diagonals of a pair are different, are exchanged and do not cross; each
diagonal that is not a `{k, k+3}` is in a pair; these are all orbits of diagonals that do not cross. `{0,2}` and `{4,0}` are in different pairs
and do not cross. (4) What is true: for two different pairs, each diagonal of the one crosses exactly one diagonal of the other, so no set of diagonals that do not cross contains both pairs. (5) The diagonal `{k, k+3}` crosses both
diagonals of the pair `Pr (k+2) = Pr (k+5)`, and no diagonal of the other two pairs.

Source: Example 13.6 of the paper on the doubled fan, type A_3.

Hand proof: For j = 3 the map k -> k+3 keeps the three diagonals {k,k+3} and exchanges their sides,
and two of them cross. It exchanges {k,k+2} and {k+3,k+5}, which do not cross; there are three such
pairs, and with the three long diagonals they are all nine diagonals. By the table a diagonal of one
pair crosses exactly one diagonal of each other pair, so no set without crossings contains two
pairs. The long diagonal {k,k+3} crosses both diagonals of the pair for k+2 and none of the other
two pairs. All tables are finite and are checked entry by entry.

Fidelity: The statement is about the hexagon and its diagonals and labellings, not about CPF(W); the
model of CPF(W) by labelled dissections is not part of it. The clause that two pairs are not in one
face replaces the stronger statement that all their diagonals cross, which is false. -/
def ROT3 : Prop :=
  ((Finset.univ.image fun k : ZMod 6 => dE k (k + 3)).card = 3 ∧ (∀ k : ZMod 6, dE k (k + 3) ∈ Dgs ∧ SwapsSides (fun x => x + 3) (dE k (k + 3))) ∧
    ∀ k k' : ZMod 6, dE k (k + 3) ≠ dE k' (k' + 3) → Cr (dE k (k + 3)) (dE k' (k' + 3))) ∧
  ((Finset.univ.image Pr).card = 3 ∧ (∀ k, Pr k ⊆ Dgs ∧ Exch (fun x => x + 3) (dE k (k + 2)) (dE (k + 3) (k + 5)) ∧ NC (dE k (k + 2)) (dE (k + 3) (k + 5))) ∧
    (∀ d ∈ Dgs, (∀ k, d ≠ dE k (k + 3)) ↔ ∃ k, d ∈ Pr k) ∧
    good (fun x => x + 3) = (Finset.univ.image fun k : ZMod 6 => {dE k (k + 3)}) ∪ Finset.univ.image Pr) ∧
  ((¬ ∀ k k', Pr k ≠ Pr k' → ∀ d ∈ Pr k, ∀ d' ∈ Pr k', Cr d d') ∧ Pr 0 ≠ Pr 1 ∧ dE 0 2 ∈ Pr 0 ∧ dE 4 0 ∈ Pr 1 ∧ NC (dE 0 2) (dE 4 0)) ∧
  ((∀ k k', Pr k ≠ Pr k' → ∀ d ∈ Pr k, ((Pr k').filter fun d' => ¬ NC d d').card = 1) ∧
    ∀ k k', Pr k ≠ Pr k' → ∀ 𝒟 : Finset (Finset (Finset (ZMod 6))), (∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, NC d d') → ¬ (Pr k ⊆ 𝒟 ∧ Pr k' ⊆ 𝒟)) ∧
  ∀ k : ZMod 6, Pr (k + 2) = Pr (k + 5) ∧ (∀ d ∈ Pr (k + 2), Cr (dE k (k + 3)) d) ∧ ∀ m, Pr m ≠ Pr (k + 2) → ∀ d ∈ Pr m, NC (dE k (k + 3)) d

/-! ### The labellings -/

/-- the set of its labelled diagonals goes to itself. the map `R^j ∘ w`
acts on the labelled diagonals by `mv σ w` with `σ k = k + j`. -/
def Kept (σ : ZMod 6 → ZMod 6) (w : Equiv.Perm (Fin 4)) (𝒟 : Finset (Finset (Finset (ZMod 6)))) (f : Fin 4 → Finset (ZMod 6)) : Prop :=
  (ldd 𝒟 f).image (mv σ w) = ldd 𝒟 f

def KEPT : Prop :=
  ∀ σ : ZMod 6 → ZMod 6, ((∃ j, ∀ k, σ k = k + j) ∨ ∃ j, ∀ k, σ k = j - k) → ∀ (w : Equiv.Perm (Fin 4)) 𝒟 f, LDis 𝒟 f →
    (Kept σ w 𝒟 f ↔ 𝒟.image (im σ) = 𝒟 ∧ ∀ c, f (w c) = (f c).image σ)

/-- the other diagonals are the three diagonals `{k, k+3}`, with 6 labellings each. There are 21 pairs of diagonals
that do not cross, and each has 12 labellings.

Source: Example 13.6 of the paper on the doubled fan, type A_3.

Hand proof: A labelling gives k labels to each polygon with k+2 corners. A diagonal that cuts off a
triangle leaves a pentagon: one label for the triangle, so 4 labellings; there are six such
diagonals. The diagonals {k,k+3} give two quadrangles, so 6 labellings; there are three of them. The
table of crossings has 21 pairs without a crossing. Such a pair gives a quadrangle and two
triangles, so 4 * 3 = 12 labellings. In the formal proof the labellings are the quadruples of
polygons that pass a test, and the quadruples are counted for each diagonal and each pair. All
tables are finite and are checked entry by entry.

Fidelity: The statement is about the hexagon and its diagonals and labellings, not about CPF(W); the
model of CPF(W) by labelled dissections is not part of it. The content is that of the example. -/
def LABELLINGS : Prop :=
  (Dgs.filter fun d => ∃ P ∈ d, P.card = 3).card = 6 ∧ (∀ d ∈ Dgs, (∃ P ∈ d, P.card = 3) → {f | LDis {d} f}.ncard = 4) ∧
  (∀ d ∈ Dgs, (¬ ∃ P ∈ d, P.card = 3) ↔ ∃ k, d = dE k (k + 3)) ∧ (Finset.univ.image fun k : ZMod 6 => dE k (k + 3)).card = 3 ∧
  (∀ k, {f | LDis {dE k (k + 3)} f}.ncard = 6) ∧
  ((Dgs.powersetCard 2).filter fun 𝒟 => ∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, NC d d').card = 21 ∧
  ∀ d ∈ Dgs, ∀ d' ∈ Dgs, d ≠ d' → NC d d' → {f | LDis {d, d'} f}.ncard = 12

/-- **`j = 0`, `w = (12)`.** Each pair of diagonals that do not cross has exactly one quadrangle `Q`; a labelling of the pair is kept if and only if the labels `1` and `2` are in `Q`; exactly two labellings are kept.

Source: Example 13.6 of the paper on the doubled fan, type A_3.

Hand proof: Two diagonals without a crossing divide the hexagon into two triangles and one
quadrangle Q. The identity of the hexagon with the exchange of the labels 1 and 2 keeps a labelling
if and only if the labels 1 and 2 are in the same polygon. A triangle has one label, so this polygon
is Q. Then the labels 3 and 4 are in the two triangles, in two ways. The formal proof checks the
uniqueness of Q and the number two for each of the pairs. All tables are finite and are checked
entry by entry.

Fidelity: The statement is about the hexagon and its diagonals and labellings, not about CPF(W); the
model of CPF(W) by labelled dissections is not part of it. The content is that of the example. -/
def SWAP12 : Prop :=
  ∀ d ∈ Dgs, ∀ d' ∈ Dgs, d ≠ d' → NC d d' → ∃ Q, (∀ X, Poly {d, d'} X ∧ X.card = 4 ↔ X = Q) ∧
    (∀ f, LDis {d, d'} f → (Kept (fun k => k) (Equiv.swap 0 1) {d, d'} f ↔ f 0 = Q ∧ f 1 = Q)) ∧
    {f | LDis {d, d'} f ∧ Kept (fun k => k) (Equiv.swap 0 1) {d, d'} f}.ncard = 2

/-- **`j = ±2`: if `w` is not a 3-cycle, there are none.

Source: Example 13.6 of the paper on the doubled fan, type A_3.

Hand proof: The three diagonals of the orbit cut off three triangles and leave one more triangle in
the middle, so each of the four triangles has one label. The rotation by 2 or -2 keeps the middle
triangle and permutes the other three in a cycle. A labelling is kept if and only if w moves the
labels as the rotation moves the triangles. So w fixes the label of the middle and is a cycle of
length 3 on the others. For such a w the label of the middle is the fixed one, and the label of one
outer triangle can be chosen in three ways and determines the rest. The formal proof counts the kept
quadruples for all 24 permutations w: 3 if w moves exactly three labels, and 0 otherwise. All tables
are finite and are checked entry by entry.

Fidelity: The statement is about the hexagon and its diagonals and labellings, not about CPF(W); the
model of CPF(W) by labelled dissections is not part of it. The content is that of the example. -/
def CYCLE3 : Prop :=
  ∀ j : ZMod 6, j = 2 ∨ j = -2 → ∀ O, O = T0 ∨ O = T1 → ∀ w : Equiv.Perm (Fin 4),
    (w.IsThreeCycle → {f | LDis O f ∧ Kept (fun k => k + j) w O f}.ncard = 3) ∧ (¬ w.IsThreeCycle → ∀ f, LDis O f → ¬ Kept (fun k => k + j) w O f)

def UNIT_EXA3ORB : Prop := DIAGS ∧ REFL1 ∧ REFL2 ∧ ROT1 ∧ ROT2 ∧ ROT3 ∧ KEPT ∧ LABELLINGS ∧ SWAP12 ∧ CYCLE3

end EXA3ORB

namespace EXA3ORB
open EXA3

/-! ### The diagonals -/

instance (d d' : Finset (Finset (ZMod 6))) : Decidable (Cr d d') := inferInstanceAs (Decidable (¬ NC d d'))
instance (σ : ZMod 6 → ZMod 6) (d : Finset (Finset (ZMod 6))) : Decidable (KeepsSides σ d) := inferInstanceAs (Decidable (im σ d = d ∧ ∀ P ∈ d, P.image σ = P))
instance (σ : ZMod 6 → ZMod 6) (d : Finset (Finset (ZMod 6))) : Decidable (SwapsSides σ d) :=
  inferInstanceAs (Decidable (im σ d = d ∧ ∀ P ∈ d, ∀ P' ∈ d, P ≠ P' → P.image σ = P' ∧ P'.image σ = P))
instance (σ : ZMod 6 → ZMod 6) (d d' : Finset (Finset (ZMod 6))) : Decidable (Exch σ d d') := inferInstanceAs (Decidable (d ≠ d' ∧ im σ d = d' ∧ im σ d' = d))

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- the ends of a diagonal as a number: `2^a + 2^b` -/
def en : Fin 9 → ℕ := ![36, 5, 40, 9, 10, 17, 18, 20, 34]
/-- the number of the diagonal with the ends `a` and `b` -/
def ix (a b : ZMod 6) : Fin 9 := ((List.finRange 9).find? fun j => en j == 2 ^ a.val ||| 2 ^ b.val).getD 0
/-- the side test for two diagonals -/
def ncb (j k : Fin 9) : Bool := (sA j &&& sA k == sA j) || (sA j &&& sB k == sA j) || (sB j &&& sA k == sB j) || (sB j &&& sB k == sB j)

theorem dE_ix : ∀ a b : ZMod 6, ∀ j, en j = 2 ^ a.val ||| 2 ^ b.val → dE a b = dgp j := by decide +kernel
theorem dE_ex : ∀ a b : ZMod 6, dE a b ∈ Dgs → en (ix a b) = 2 ^ a.val ||| 2 ^ b.val := by decide +kernel
theorem dE_ixx {a b : ZMod 6} (h : en (ix a b) = 2 ^ a.val ||| 2 ^ b.val) : dE a b = dgp (ix a b) := dE_ix a b _ h

theorem nc_ix (j k : Fin 9) : NC (dgp j) (dgp k) ↔ ncb j k = true := by
  unfold NC ncb dgp dg
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, msk_sub, sA_eq, sB_eq, Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem mem_dgs (d : Finset (Finset (ZMod 6))) : d ∈ Dgs ↔ ∃ j, dgp j = d := by rw [← dgp_all]; simp
theorem dgp_mem (j : Fin 9) : dgp j ∈ Dgs := (mem_dgs _).2 ⟨j, rfl⟩

theorem mem_msk (c : ZMod 6) (X : Finset (ZMod 6)) : c ∈ X ↔ (msk X).testBit c.val = true := by
  conv_lhs => rw [← ums_msk X]
  unfold ums; simp

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem ends_ix : ∀ a b c e : ZMod 6, en (ix a b) = 2 ^ a.val ||| 2 ^ b.val → en (ix c e) = 2 ^ c.val ||| 2 ^ e.val → (ncb (ix a b) (ix c e) = false ↔ c ≠ a ∧ c ≠ b ∧ e ≠ a ∧ e ≠ b ∧
    ¬ ((sA (ix a b)).testBit c.val = true ∧ (sA (ix a b)).testBit e.val = true) ∧ ¬ ((sB (ix a b)).testBit c.val = true ∧ (sB (ix a b)).testBit e.val = true)) := by decide +kernel

theorem cr_ix (j k : Fin 9) : Cr (dgp j) (dgp k) ↔ ncb j k = false := by unfold Cr; rw [nc_ix, Bool.not_eq_true]

theorem d02 : dE 0 2 = dgp 1 := dE_ix _ _ _ (by decide)
theorem d24 : dE 2 4 = dgp 7 := dE_ix _ _ _ (by decide)
theorem d40 : dE 4 0 = dgp 5 := dE_ix _ _ _ (by decide)
theorem d04 : dE 0 4 = dgp 5 := dE_ix _ _ _ (by decide)
theorem d13 : dE 1 3 = dgp 4 := dE_ix _ _ _ (by decide)
theorem d35 : dE 3 5 = dgp 2 := dE_ix _ _ _ (by decide)
theorem d51 : dE 5 1 = dgp 8 := dE_ix _ _ _ (by decide)
theorem d15 : dE 1 5 = dgp 8 := dE_ix _ _ _ (by decide)
theorem d03 : dE 0 3 = dgp 3 := dE_ix _ _ _ (by decide)
theorem d14 : dE 1 4 = dgp 6 := dE_ix _ _ _ (by decide)
theorem d25 : dE 2 5 = dgp 0 := dE_ix _ _ _ (by decide)

theorem dgs_nine : Dgs = {dE 0 2, dE 1 3, dE 2 4, dE 3 5, dE 4 0, dE 5 1, dE 0 3, dE 1 4, dE 2 5} := by
  rw [d02, d13, d24, d35, d40, d51, d03, d14, d25, ← dgp_all, show (Finset.univ : Finset (Fin 9)) = {1, 4, 7, 2, 5, 8, 3, 6, 0} by decide]
  simp only [Finset.image_insert, Finset.image_singleton]

theorem dE_comm (a b : ZMod 6) : dE a b = dE b a := by unfold dE; exact Finset.pair_comm _ _

theorem diags : DIAGS := by
  refine ⟨dgs_nine, dE_comm, fun a b c e h h' => ?_⟩
  have h1 := dE_ex a b h
  have h2 := dE_ex c e h'
  rw [dE_ixx h1, dE_ixx h2, cr_ix, ends_ix a b c e h1 h2]
  unfold dgp dg
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, mem_msk, sA_eq, sB_eq]

/-! ### The orbits -/

/-- the orbit of a number -/
def oi (τ : Fin 9 → Fin 9) (i : Fin 9) : Finset (Fin 9) := (Finset.range 6).image fun n => τ^[n] i
/-- the orbits of numbers without crossing -/
def gi (τ : Fin 9 → Fin 9) : Finset (Finset (Fin 9)) := (Finset.univ.image (oi τ)).filter fun o => ∀ a ∈ o, ∀ b ∈ o, ncb a b = true

section Orb
variable {σ : ZMod 6 → ZMod 6} {τ : Fin 9 → Fin 9} (h : ∀ j, im σ (dgp j) = dgp (τ j))
include h

theorem orb_ix (i : Fin 9) : orb σ (dgp i) = (oi τ i).image dgp := by
  unfold orb oi
  rw [Finset.image_image]
  refine Finset.image_congr fun n _ => ?_
  exact ((show Function.Semiconj dgp τ (im σ) from fun j => (h j).symm).iterate_right n i).symm

theorem good_ix : good σ = (gi τ).image fun o => o.image dgp := by
  ext O
  unfold good gi
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, h2⟩
    obtain ⟨j, rfl⟩ := (mem_dgs d).1 hd
    rw [orb_ix h] at h2 ⊢
    exact ⟨_, ⟨⟨j, rfl⟩, fun a ha b hb => (nc_ix a b).1 (h2 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)).2⟩, rfl⟩
  · rintro ⟨-, ⟨⟨j, rfl⟩, h2⟩, rfl⟩
    refine ⟨⟨dgp j, dgp_mem j, orb_ix h j⟩, fun d hd d' hd' => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hd'
    exact ⟨dgp_mem a, (nc_ix a b).2 (h2 a ha b hb)⟩

theorem cr_im {d : Finset (Finset (ZMod 6))} (hd : d ∈ Dgs) {p : Fin 9 → Prop} (hp : ∀ j, p j → ncb j (τ j) = false) (h2 : ∀ j, d = dgp j → p j) : Cr d (im σ d) := by
  obtain ⟨j, rfl⟩ := (mem_dgs d).1 hd
  rw [h, cr_ix]; exact hp j (h2 j rfl)

end Orb

def t1 : Fin 9 → Fin 9 := ![0, 8, 7, 6, 5, 4, 3, 2, 1]
def t2 : Fin 9 → Fin 9 := ![6, 5, 4, 3, 2, 1, 0, 7, 8]
def r1 : Fin 9 → Fin 9 := ![3, 4, 5, 6, 7, 8, 0, 2, 1]
theorem im_1 : ∀ j, im (fun k => 1 - k) (dgp j) = dgp (t1 j) := by decide +kernel
theorem im_2 : ∀ j, im (fun k => -k) (dgp j) = dgp (t2 j) := by decide +kernel
theorem im_r : ∀ i : ZMod 6, ∀ j, im (fun k => k + i) (dgp j) = dgp (r1^[i.val] j) := by decide +kernel

theorem refl1 : REFL1 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, fun d hd h1 h2 h3 => ?_, ?_, ?_, ?_⟩
  · rw [d04, d13, nc_ix]; decide
  · refine cr_im im_1 hd (p := fun j => j ≠ 0 ∧ j ≠ 5 ∧ j ≠ 4) (by decide) fun j hj => ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact h1 (hj.trans d25.symm)
    · exact h2 (hj.trans d04.symm)
    · exact h3 (hj.trans d13.symm)
  · rw [d25, d04, cr_ix]; decide
  · rw [d25, d13, cr_ix]; decide
  · rw [good_ix im_1, d25, d04, d13, show gi t1 = {{0}, {5, 4}} by decide +kernel]
    simp only [Finset.image_insert, Finset.image_singleton]

theorem refl2 : REFL2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · rw [d02, d04, nc_ix]; decide
  · rw [d13, d35, nc_ix]; decide
  · rw [d14, d25, cr_ix]; decide
  · rw [good_ix im_2, show gi t2 = {{8}, {7}, {1, 5}, {3}, {4, 2}} by decide +kernel, show (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by decide]
    simp only [Finset.image_insert, Finset.image_singleton]
    unfold O5
    rw [← d15, ← d24, ← d02, ← d04, ← d03, ← d13, ← d35]
    rfl

theorem rot1 : ROT1 := by
  intro j hj
  refine ⟨fun d hd => cr_im (im_r j) hd (p := fun _ => True) ?_ fun _ _ => trivial, ?_⟩
  · revert j; decide +kernel
  · rw [good_ix (im_r j), show gi (r1^[j.val]) = ∅ by revert j; decide +kernel, Finset.image_empty]

/-- a set of diagonals that do not cross does not contain two sets with a crossing between them -/
theorem no_both {A B 𝒟 : Finset (Finset (Finset (ZMod 6)))} (h : ∃ d ∈ A, ∃ d' ∈ B, ¬ NC d d') (h𝒟 : ∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, NC d d') : ¬ (A ⊆ 𝒟 ∧ B ⊆ 𝒟) := by
  rintro ⟨hA, hB⟩
  obtain ⟨d, hd, d', hd', hc⟩ := h
  exact hc (h𝒟 d (hA hd) d' (hB hd'))

theorem card_cr (S : Finset (Fin 9)) (j : Fin 9) : ((S.image dgp).filter fun d' => ¬ NC (dgp j) d').card = (S.filter fun k => ncb j k = false).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ dgp_inj]
  exact congrArg _ (Finset.filter_congr fun k _ => cr_ix j k)

theorem T0_ix : T0 = ({1, 7, 5} : Finset (Fin 9)).image dgp := by unfold T0; rw [d02, d24, d40]; simp only [Finset.image_insert, Finset.image_singleton]
theorem T1_ix : T1 = ({4, 2, 8} : Finset (Fin 9)).image dgp := by unfold T1; rw [d13, d35, d51]; simp only [Finset.image_insert, Finset.image_singleton]
theorem lng_en : ∀ k : ZMod 6, en (ix k (k + 3)) = 2 ^ k.val ||| 2 ^ (k + 3).val := by decide +kernel
theorem lng_ix (k : ZMod 6) : dE k (k + 3) = dgp (ix k (k + 3)) := dE_ixx (lng_en k)
theorem mem_ix {S : Finset (Fin 9)} {j : Fin 9} : dgp j ∈ S.image dgp ↔ j ∈ S := by simp [dgp_inj.eq_iff]

theorem rot2 : ROT2 := by
  refine ⟨fun j hj => ⟨fun k => ⟨lng_ix k ▸ dgp_mem _, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ⟨by simp [T0], by simp [T1], ?_⟩, ?_, ?_, fun 𝒟 h => no_both ⟨dE 0 2, by simp [T0], dE 1 3, by simp [T1], ?_⟩ h⟩
  · rw [lng_ix, im_r, cr_ix]; revert j k; decide +kernel
  · rw [T0_ix]
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
    rw [orb_ix (im_r j)]; congr 1
    revert j i; decide +kernel
  · rw [T1_ix]
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
    rw [orb_ix (im_r j)]; congr 1
    revert j i; decide +kernel
  · rw [good_ix (im_r j), T0_ix, T1_ix, show gi (r1^[j.val]) = {{1, 7, 5}, {4, 2, 8}} by revert j; decide +kernel, Finset.image_insert, Finset.image_singleton]
  · intro d hd
    obtain ⟨j, rfl⟩ := (mem_dgs d).1 hd
    simp only [lng_ix, T0_ix, T1_ix, mem_ix, ne_eq, dgp_inj.eq_iff]
    revert j; decide +kernel
  · rw [T0_ix, Finset.card_image_of_injective _ dgp_inj]; decide
  · rw [T1_ix, Finset.card_image_of_injective _ dgp_inj]; decide
  · rw [T0_ix, T1_ix, Finset.disjoint_image dgp_inj]; decide
  · intro h
    have := h (dE 0 2) (by simp [T0]) (dE 3 5) (by simp [T1])
    rw [d02, d35, cr_ix] at this
    exact absurd this (by decide)
  · rw [d02, d35, nc_ix]; decide
  · intro d hd
    rw [T0_ix] at hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
    rw [T1_ix, card_cr]; revert i; decide
  · intro d hd
    rw [T1_ix] at hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
    rw [T0_ix, card_cr]; revert i; decide
  · rw [d02, d13, nc_ix]; decide

/-- the numbers of the two diagonals of a pair -/
def pri (k : ZMod 6) : Finset (Fin 9) := {ix k (k + 2), ix (k + 3) (k + 5)}
theorem pr1 (k : ZMod 6) : dE k (k + 2) = dgp (ix k (k + 2)) := dE_ixx (by revert k; decide +kernel)
theorem pr2 (k : ZMod 6) : dE (k + 3) (k + 5) = dgp (ix (k + 3) (k + 5)) := dE_ixx (by revert k; decide +kernel)
theorem Pr_ix (k : ZMod 6) : Pr k = (pri k).image dgp := by unfold Pr pri; rw [pr1, pr2, Finset.image_insert, Finset.image_singleton]
theorem img_inj : Function.Injective fun S : Finset (Fin 9) => S.image dgp := Finset.image_injective dgp_inj
theorem Pr_ne {k k' : ZMod 6} : Pr k ≠ Pr k' ↔ pri k ≠ pri k' := by rw [Pr_ix, Pr_ix]; exact img_inj.ne_iff

theorem swaps3 : ∀ k : ZMod 6, SwapsSides (fun x => x + 3) (dE k (k + 3)) := by decide +kernel
theorem lng_card : (Finset.univ.image fun k : ZMod 6 => dE k (k + 3)).card = 3 := by
  simp only [lng_ix]
  rw [show (Finset.univ.image fun k : ZMod 6 => dgp (ix k (k + 3))) = (Finset.univ.image fun k : ZMod 6 => ix k (k + 3)).image dgp by rw [Finset.image_image]; rfl,
    Finset.card_image_of_injective _ dgp_inj]
  decide +kernel

theorem rot3 : ROT3 := by
  refine ⟨⟨lng_card, fun k => ⟨lng_ix k ▸ dgp_mem _, swaps3 k⟩, fun k k' h => ?_⟩, ⟨?_, fun k => ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ⟨fun h => ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, fun k k' h 𝒟 => no_both ?_⟩, fun k => ⟨?_, ?_, fun m h => ?_⟩⟩
  · rw [lng_ix, lng_ix] at h ⊢
    rw [cr_ix]
    have h := fun e => h (congrArg dgp e)
    revert k k'; decide +kernel
  · rw [show (Finset.univ.image Pr) = (Finset.univ.image pri).image fun S => S.image dgp by rw [Finset.image_image]; exact Finset.image_congr fun k _ => Pr_ix k, Finset.card_image_of_injective _ img_inj]
    decide +kernel
  · intro d hd
    rw [Pr_ix] at hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hd
    exact dgp_mem i
  · rw [pr1, pr2, dgp_inj.ne_iff]; revert k; decide +kernel
  · rw [pr1, pr2, im_r, dgp_inj.eq_iff]; revert k; decide +kernel
  · rw [pr1, pr2, im_r, dgp_inj.eq_iff]; revert k; decide +kernel
  · rw [pr1, pr2, nc_ix]; revert k; decide +kernel
  · intro d hd
    obtain ⟨j, rfl⟩ := (mem_dgs d).1 hd
    simp only [lng_ix, Pr_ix, mem_ix, ne_eq, dgp_inj.eq_iff]
    revert j; decide +kernel
  · rw [good_ix (im_r 3), show gi (r1^[(3 : ZMod 6).val]) = (Finset.univ.image fun k : ZMod 6 => {ix k (k + 3)}) ∪ Finset.univ.image pri by decide +kernel, Finset.image_union, Finset.image_image, Finset.image_image]
    congr 1
    · refine Finset.image_congr fun k _ => ?_
      simp only [Function.comp, Finset.image_singleton, lng_ix]
    · exact Finset.image_congr fun k _ => (Pr_ix k).symm
  · have := h 0 1 (Pr_ne.2 (by decide +kernel)) (dE 0 2) (by simp [Pr]) (dE 4 0) (by rw [show (4 : ZMod 6) = 1 + 3 by decide, show (0 : ZMod 6) = 1 + 5 by decide]; simp [Pr])
    rw [d02, d40, cr_ix] at this
    exact absurd this (by decide)
  · exact Pr_ne.2 (by decide +kernel)
  · simp [Pr]
  · rw [Pr_ix, d40, mem_ix]; decide +kernel
  · rw [d02, d40, nc_ix]; decide
  · intro k k' h d hd
    rw [Pr_ne] at h
    rw [Pr_ix] at hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
    rw [Pr_ix, card_cr]; revert k k' i; decide +kernel
  · rw [Pr_ne] at h
    have h2 : ∃ i ∈ pri k, ∃ i' ∈ pri k', ncb i i' = false := by revert k k'; decide +kernel
    obtain ⟨i, hi, i', hi', h3⟩ := h2
    exact ⟨_, by rw [Pr_ix]; exact mem_ix.2 hi, _, by rw [Pr_ix]; exact mem_ix.2 hi', (cr_ix i i').2 h3⟩
  · rw [Pr_ix, Pr_ix]; congr 1; revert k; decide +kernel
  · intro d hd
    rw [Pr_ix] at hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
    rw [lng_ix, cr_ix]; revert k i; decide +kernel
  · intro d hd
    rw [Pr_ne] at h
    rw [Pr_ix] at hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
    rw [lng_ix, nc_ix]; revert k m i; decide +kernel

end EXA3ORB

namespace EXA3ORB
open EXA3
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ### Kept labellings -/

theorem pinv (w : Equiv.Perm (Fin 4)) (c : Fin 4) : w⁻¹ (w c) = c := w.symm_apply_apply c
theorem pinv' (w : Equiv.Perm (Fin 4)) (c : Fin 4) : w (w⁻¹ c) = c := w.apply_symm_apply c

theorem im_equiv_symm (e : ZMod 6 ≃ ZMod 6) (X : Finset (ZMod 6)) : (X.image e).image e.symm = X := by
  rw [Finset.image_image, Equiv.symm_comp_self, Finset.image_id]
theorem im_symm (e : ZMod 6 ≃ ZMod 6) (d : Finset (Finset (ZMod 6))) : im e.symm (im e d) = d := by
  unfold im
  rw [Finset.image_image]
  exact (Finset.image_congr fun P _ => im_equiv_symm e P).trans Finset.image_id
theorem im_im_symm (e : ZMod 6 ≃ ZMod 6) (𝒟 : Finset (Finset (Finset (ZMod 6)))) : (𝒟.image (im e)).image (im e.symm) = 𝒟 := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun d _ => im_symm e d).trans Finset.image_id

theorem poly_im (e : ZMod 6 ≃ ZMod 6) {𝒟 : Finset (Finset (Finset (ZMod 6)))} {X : Finset (ZMod 6)} (h : Poly 𝒟 X) : Poly (𝒟.image (im e)) (X.image e) := by
  refine ⟨fun d hd => ?_, fun Y hY h2 => ?_⟩
  · obtain ⟨d, h0, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨P, hP, hXP⟩ := h.1 d h0
    exact ⟨_, Finset.mem_image_of_mem _ hP, Finset.image_subset_image hXP⟩
  · have h3 := h.2 (Y.image e.symm) (by rw [← im_equiv_symm e X]; exact Finset.image_subset_image hY) fun d hd => by
      obtain ⟨P, hP, hYP⟩ := h2 _ (Finset.mem_image_of_mem _ hd)
      obtain ⟨P, h0, rfl⟩ := Finset.mem_image.1 hP
      exact ⟨P, h0, by rw [← im_equiv_symm e P]; exact Finset.image_subset_image hYP⟩
    rw [← h3]
    exact (im_equiv_symm e.symm Y).symm

/-- a symmetry of the hexagon maps labelled dissections to labelled dissections -/
theorem ldis_im (e : ZMod 6 ≃ ZMod 6) (he : ∀ d ∈ Dgs, im e d ∈ Dgs) (w : Equiv.Perm (Fin 4)) {𝒟 : Finset (Finset (Finset (ZMod 6)))} {f : Fin 4 → Finset (ZMod 6)} (h : LDis 𝒟 f) :
    LDis (𝒟.image (im e)) fun c => (f (w⁻¹ c)).image e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun d hd => ?_, fun d hd d' hd' => ?_, fun c => poly_im e (h3 _), fun X hX => ?_⟩
  · obtain ⟨d, h0, rfl⟩ := Finset.mem_image.1 hd
    exact he d (h1 h0)
  · obtain ⟨d, h0, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨d', h0', rfl⟩ := Finset.mem_image.1 hd'
    obtain ⟨P, hP, P', hP', hs⟩ := h2 d h0 d' h0'
    exact ⟨_, Finset.mem_image_of_mem _ hP, _, Finset.mem_image_of_mem _ hP', Finset.image_subset_image hs⟩
  · have hX' := poly_im e.symm hX
    rw [im_im_symm] at hX'
    have h5 := h4 _ hX'
    rw [Finset.card_image_of_injective _ e.symm.injective] at h5
    rw [h5]
    congr 1
    refine Finset.card_equiv w fun c => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pinv]
    constructor
    · intro h6; rw [h6]; exact im_equiv_symm e.symm X
    · intro h6; rw [← h6]; exact (im_equiv_symm e _).symm

theorem ldd_im (e : ZMod 6 ≃ ZMod 6) (w : Equiv.Perm (Fin 4)) (𝒟 : Finset (Finset (Finset (ZMod 6)))) (f : Fin 4 → Finset (ZMod 6)) :
    (ldd 𝒟 f).image (mv e w) = ldd (𝒟.image (im e)) fun c => (f (w⁻¹ c)).image e := by
  unfold ldd mv
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun d _ => ?_
  dsimp only [Function.comp, im]
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun P _ => ?_
  dsimp only [Function.comp]
  refine Prod.ext rfl ?_
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.image_subset_image_iff e.injective]
  exact ⟨by rintro ⟨a, ha, rfl⟩; rwa [pinv], fun h => ⟨_, h, pinv' w c⟩⟩

theorem kept_iff (e : ZMod 6 ≃ ZMod 6) (he : ∀ d ∈ Dgs, im e d ∈ Dgs) (w : Equiv.Perm (Fin 4)) {𝒟 : Finset (Finset (Finset (ZMod 6)))} {f : Fin 4 → Finset (ZMod 6)} (h : LDis 𝒟 f) :
    Kept e w 𝒟 f ↔ 𝒟.image (im e) = 𝒟 ∧ ∀ c, f (w c) = (f c).image e := by
  unfold Kept
  rw [ldd_im]
  constructor
  · intro h2
    obtain ⟨h3, h4⟩ := ldd_det _ _ _ _ (ldis_im e he w h) h h2
    refine ⟨h3, fun c => ?_⟩
    have := congrFun h4 (w c)
    rw [pinv] at this
    exact this.symm
  · rintro ⟨h3, h4⟩
    rw [h3]
    congr 1
    funext c
    rw [← h4, pinv']

theorem im_refl : ∀ i : ZMod 6, ∀ j, ∃ k, im (fun k => i - k) (dgp j) = dgp k := by
  intro i j
  refine ⟨r1^[(i - 1).val] (t1 j), ?_⟩
  rw [← im_r, ← im_1]
  unfold im
  rw [Finset.image_image]
  refine Finset.image_congr fun P _ => ?_
  dsimp only [Function.comp]
  rw [Finset.image_image]
  refine Finset.image_congr fun x _ => ?_
  dsimp only [Function.comp]
  ring

theorem kept : KEPT := by
  rintro σ (⟨j, hj⟩ | ⟨j, hj⟩) w 𝒟 f h
  · obtain rfl : σ = Equiv.addRight j := funext hj
    refine kept_iff _ (fun d hd => ?_) w h
    obtain ⟨i, rfl⟩ := (mem_dgs d).1 hd
    exact (mem_dgs _).2 ⟨_, (im_r j i).symm⟩
  · obtain rfl : σ = Equiv.subLeft j := funext hj
    refine kept_iff _ (fun d hd => ?_) w h
    obtain ⟨i, rfl⟩ := (mem_dgs d).1 hd
    obtain ⟨k, hk⟩ := im_refl j i
    exact (mem_dgs _).2 ⟨k, hk.symm⟩

/-! ### The numbers of the labellings -/

/-- the quadruples of polygon numbers of the labellings of `K` with the property `q` -/
def Lb (K : Finset (Fin 9)) (q : (Fin 4 → ℕ) → Bool) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((pm K).toFinset ×ˢ (pm K).toFinset ×ˢ (pm K).toFinset ×ˢ (pm K).toFinset).filter fun t => cnd K ![t.1, t.2.1, t.2.2.1, t.2.2.2] ∧ q ![t.1, t.2.1, t.2.2.1, t.2.2.2] = true

theorem ncard_lab {K : Finset (Fin 9)} (hK : cok K) (q : (Fin 4 → ℕ) → Bool) (p : (Fin 4 → Finset (ZMod 6)) → Prop) (hp : ∀ f, LDis (K.image dgp) f → (p f ↔ q (fun c => msk (f c)) = true)) :
    {f | LDis (K.image dgp) f ∧ p f}.ncard = (Lb K q).card := by
  have hb : Set.BijOn (fun f : Fin 4 → Finset (ZMod 6) => (msk (f 0), msk (f 1), msk (f 2), msk (f 3))) {f | LDis (K.image dgp) f ∧ p f} ↑(Lb K q) := by
    refine ⟨fun f hf => ?_, fun f _ g _ h => ?_, fun t ht => ?_⟩
    · have h1 := (ldis_iff K f).1 hf.1
      have e := vec4 fun c => msk (f c)
      simp only [Lb, Finset.coe_filter, Finset.mem_product, List.mem_toFinset, Set.mem_ofPred_eq]
      rw [e]
      exact ⟨⟨h1.2.1 0, h1.2.1 1, h1.2.1 2, h1.2.1 3⟩, h1.2.2, (hp f hf.1).1 hf.2⟩
    · simp only [Prod.mk.injEq] at h
      funext c
      fin_cases c
      · exact msk_inj h.1
      · exact msk_inj h.2.1
      · exact msk_inj h.2.2.1
      · exact msk_inj h.2.2.2
    · obtain ⟨a, b, c, d⟩ := t
      simp only [Lb, Finset.coe_filter, Finset.mem_product, List.mem_toFinset, Set.mem_ofPred_eq] at ht
      obtain ⟨⟨ha, hb, hc, hd⟩, h2, h3⟩ := ht
      have u : ∀ {m}, m ∈ pm K → msk (ums m) = m := fun hm => msk_ums _ ((mem_pm K _).1 hm).1
      have e : (fun i => msk (ums (![a, b, c, d] i))) = ![a, b, c, d] := by
        funext i; fin_cases i
        exacts [u ha, u hb, u hc, u hd]
      have h4 : LDis (K.image dgp) fun i => ums (![a, b, c, d] i) := by
        rw [ldis_iff, e]
        refine ⟨hK, fun i => ?_, h2⟩
        rw [congrFun e i]
        fin_cases i
        exacts [ha, hb, hc, hd]
      refine ⟨_, ⟨h4, (hp _ h4).2 (by rw [e]; exact h3)⟩, ?_⟩
      exact Prod.ext (u ha) (Prod.ext (u hb) (Prod.ext (u hc) (u hd)))
  rw [← Set.ncard_coe_finset, ← hb.image_eq, hb.injOn.ncard_image]

theorem ncard_all {K : Finset (Fin 9)} (hK : cok K) : {f | LDis (K.image dgp) f}.ncard = (Lb K fun _ => true).card := by
  rw [← ncard_lab hK (fun _ => true) (fun _ => True) fun f _ => by simp]
  simp

theorem cok_two {j k : Fin 9} (h : NC (dgp j) (dgp k)) : cok {j, k} := by
  rw [nc_ix] at h
  revert j k; decide +kernel

theorem lab1 : ∀ j : Fin 9, cok {j} ∧ (Lb {j} fun _ => true).card = if (ums (sA j)).card = 3 ∨ (ums (sB j)).card = 3 then 4 else 6 := by decide +kernel
theorem lab2 : ∀ j k : Fin 9, j ≠ k → ncb j k = true → (Lb {j, k} fun _ => true).card = 12 := by decide +kernel

theorem tri_ix (j : Fin 9) : (∃ P ∈ dgp j, P.card = 3) ↔ (ums (sA j)).card = 3 ∨ (ums (sB j)).card = 3 := by
  unfold dgp dg
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, ← sA_eq, ← sB_eq, ums_msk]

theorem tri_lng : ∀ j : Fin 9, (¬ ((ums (sA j)).card = 3 ∨ (ums (sB j)).card = 3)) ↔ ∃ k : ZMod 6, j = ix k (k + 3) := by decide +kernel
theorem tri_card : (Finset.univ.filter fun j : Fin 9 => (ums (sA j)).card = 3 ∨ (ums (sB j)).card = 3).card = 6 := by decide +kernel
theorem pairs21 : (((Finset.univ : Finset (Fin 9)).powersetCard 2).filter fun K => ∀ j ∈ K, ∀ k ∈ K, ncb j k = true).card = 21 := by decide +kernel

theorem pow_ix : Dgs.powersetCard 2 = ((Finset.univ : Finset (Fin 9)).powersetCard 2).image fun S => S.image dgp := by
  ext D
  simp only [Finset.mem_powersetCard, Finset.mem_image, ← dgp_all, Finset.subset_image_iff]
  constructor
  · rintro ⟨⟨S, hS, rfl⟩, h⟩
    exact ⟨S, ⟨Finset.subset_univ _, by rwa [Finset.card_image_of_injective _ dgp_inj] at h⟩, rfl⟩
  · rintro ⟨S, ⟨-, h⟩, rfl⟩
    exact ⟨⟨S, Finset.subset_univ _, rfl⟩, by rwa [Finset.card_image_of_injective _ dgp_inj]⟩

theorem labellings : LABELLINGS := by
  refine ⟨?_, fun d hd h => ?_, fun d hd => ?_, lng_card, fun k => ?_, ?_, fun d hd d' hd' h h2 => ?_⟩
  · rw [← dgp_all, Finset.filter_image, Finset.card_image_of_injective _ dgp_inj]
    exact (congrArg Finset.card (Finset.filter_congr fun j _ => tri_ix j)).trans tri_card
  · obtain ⟨j, rfl⟩ := (mem_dgs d).1 hd
    have h1 := lab1 j
    rw [ite_eq_left ((tri_ix j).1 h)] at h1
    have h3 := (ncard_all h1.1).trans h1.2
    rwa [Finset.image_singleton] at h3
  · obtain ⟨j, rfl⟩ := (mem_dgs d).1 hd
    rw [tri_ix, tri_lng]
    simp only [lng_ix, dgp_inj.eq_iff]
  · have h1 := lab1 (ix k (k + 3))
    rw [ite_eq_right ((tri_lng _).2 ⟨k, rfl⟩)] at h1
    have h3 := (ncard_all h1.1).trans h1.2
    rwa [Finset.image_singleton, ← lng_ix] at h3
  · rw [pow_ix, Finset.filter_image, Finset.card_image_of_injective _ img_inj]
    refine (congrArg Finset.card (Finset.filter_congr fun K _ => ?_)).trans pairs21
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, nc_ix]
  · obtain ⟨j, rfl⟩ := (mem_dgs d).1 hd
    obtain ⟨k, rfl⟩ := (mem_dgs d').1 hd'
    have h3 := (ncard_all (cok_two h2)).trans (lab2 j k (fun e => h (congrArg dgp e)) ((nc_ix j k).1 h2))
    rwa [Finset.image_insert, Finset.image_singleton] at h3

/-! ### `j = 0`, `w = (12)` -/

theorem swap_ev : ∀ j k : Fin 9, j ≠ k → ncb j k = true → ∃ m ∈ pm {j, k}, (ums m).card = 4 ∧ (∀ m' ∈ pm {j, k}, (ums m').card = 4 → m' = m) ∧
    (∀ t ∈ Lb {j, k} fun F => F 0 == F 1, t.1 = m) ∧ (Lb {j, k} fun F => F 0 == F 1).card = 2 := by decide +kernel

theorem swap12 : SWAP12 := by
  intro d hd d' hd' h h2
  obtain ⟨j, rfl⟩ := (mem_dgs d).1 hd
  obtain ⟨k, rfl⟩ := (mem_dgs d').1 hd'
  have hK := cok_two h2
  obtain ⟨m, hm, h3, h4, h5, h6⟩ := swap_ev j k (fun e => h (congrArg dgp e)) ((nc_ix j k).1 h2)
  have e : ({dgp j, dgp k} : Finset (Finset (Finset (ZMod 6)))) = ({j, k} : Finset (Fin 9)).image dgp := by rw [Finset.image_insert, Finset.image_singleton]
  have hlt := ((mem_pm _ m).1 hm).1
  rw [e]
  have hkept : ∀ f, LDis (({j, k} : Finset (Fin 9)).image dgp) f → (Kept (fun x => x) (Equiv.swap 0 1) (({j, k} : Finset (Fin 9)).image dgp) f ↔ f 0 = f 1) := fun f hf => by
    rw [kept (fun x => x) (Or.inl ⟨0, fun x => (add_zero x).symm⟩) _ _ f hf]
    have e1 : im (fun x => x) = id := funext fun d => by unfold im; simp
    rw [e1, Finset.image_id]
    simp only [Finset.image_id', true_and]
    constructor
    · intro h7; have := h7 1; rwa [Equiv.swap_apply_right] at this
    · intro h7 c
      fin_cases c
      · exact h7.symm
      · exact h7
      · rfl
      · rfl
  refine ⟨ums m, fun X => ?_, fun f hf => ?_, ?_⟩
  · rw [poly_iff]
    constructor
    · rintro ⟨h7, h8⟩
      have := h4 _ h7 (by rw [ums_msk]; exact h8)
      rw [← this, ums_msk]
    · rintro rfl
      rw [msk_ums m hlt]; exact ⟨hm, h3⟩
  · rw [hkept f hf]
    constructor
    · intro h7
      have h1 := (ldis_iff _ f).1 hf
      have ev := vec4 fun c => msk (f c)
      have h8 := h5 (msk (f 0), msk (f 1), msk (f 2), msk (f 3)) (by
        simp only [Lb, Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
        rw [ev]
        exact ⟨⟨h1.2.1 0, h1.2.1 1, h1.2.1 2, h1.2.1 3⟩, h1.2.2, by simp only [h7, beq_self_eq_true]⟩)
      have h9 : f 0 = ums m := by rw [← h8]; exact (ums_msk _).symm
      exact ⟨h9, h7 ▸ h9⟩
    · rintro ⟨h7, h8⟩; rw [h7, h8]
  · refine (ncard_lab hK _ _ fun f hf => ?_).trans h6
    · rw [hkept f hf, beq_iff_eq]
      exact ⟨fun h7 => congrArg msk h7, fun h7 => msk_inj h7⟩

/-! ### `j = ±2` -/

/-- the test of a kept labelling in numbers -/
def kq (j : ZMod 6) (w : Equiv.Perm (Fin 4)) (F : Fin 4 → ℕ) : Bool := decide (∀ c, F (w c) = msk ((ums (F c)).image fun k => k + j))

theorem cyc_ev : ∀ j : ZMod 6, j = 2 ∨ j = -2 → ∀ K : Finset (Fin 9), K = {1, 7, 5} ∨ K = {4, 2, 8} → cok K ∧ ∀ w : Equiv.Perm (Fin 4),
    (Lb K (kq j w)).card = if w.support.card = 3 then 3 else 0 := by
  rintro j (rfl | rfl) K (rfl | rfl) <;> decide +kernel

theorem orbit_im : ∀ j : ZMod 6, j = 2 ∨ j = -2 → ∀ K : Finset (Fin 9), K = {1, 7, 5} ∨ K = {4, 2, 8} → K.image (r1^[j.val]) = K := by
  rintro j (rfl | rfl) K (rfl | rfl) <;> decide +kernel

theorem cycle3 : CYCLE3 := by
  intro j hj O hO w
  obtain ⟨K, hK, rfl⟩ : ∃ K : Finset (Fin 9), (K = {1, 7, 5} ∨ K = {4, 2, 8}) ∧ O = K.image dgp := by
    rcases hO with rfl | rfl
    · exact ⟨_, Or.inl rfl, T0_ix⟩
    · exact ⟨_, Or.inr rfl, T1_ix⟩
  obtain ⟨h1, h2⟩ := cyc_ev j hj K hK
  have hD : (K.image dgp).image (im fun k => k + j) = K.image dgp := by
    conv_rhs => rw [← orbit_im j hj K hK]
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun i _ => im_r j i
  have h3 := ncard_lab h1 (kq j w) (fun f => Kept (fun k => k + j) w (K.image dgp) f) fun f hf => by
    rw [kept (fun k => k + j) (Or.inl ⟨j, fun _ => rfl⟩) _ _ f hf, and_iff_right hD]
    unfold kq
    simp only [decide_eq_true_eq, ums_msk]
    exact forall_congr' fun c => ⟨fun h => congrArg msk h, fun h => msk_inj h⟩
  rw [h2 w] at h3
  rw [← card_support_eq_three_iff]
  refine ⟨fun h => by rw [h3, ite_eq_left h], fun h f hf hk => ?_⟩
  rw [ite_eq_right h] at h3
  have hfin : {f | LDis (K.image dgp) f ∧ Kept (fun k => k + j) w (K.image dgp) f}.Finite := Set.toFinite _
  have := (Set.ncard_eq_zero hfin).1 h3
  exact (Set.eq_empty_iff_forall_notMem.1 this f) ⟨hf, hk⟩

theorem dE_comm_bridge : @EXA3ORB.dE_comm = @FANGAPBX.dE_comm := rfl

/-- Source: Example 13.6 of the paper on the doubled fan (type A_3, the orbits of the diagonals of a
hexagon and their labellings).

Hand proof: The statement is the list of ten clauses, and each has its own proof above. A diagonal
of the hexagon is one of nine; it is coded by a number from 0 to 8, and crossing becomes a test on
the two sides of the diagonals. The nine diagonals, the images under k -> 1-k, k -> -k and k -> k+j,
the orbits, and the pairs that cross are then finite tables, which are checked entry by entry. A
labelled dissection is coded by the four polygons of the labels 1, 2, 3, 4, and the numbers of
labellings are counted in the same way. That a symmetry of the hexagon with a permutation of the
labels keeps a labelled dissection if and only if it keeps the dissection and moves the polygon of c
to the polygon of w(c) is proved in general, because the labelled diagonals determine the dissection
and the labelling.

Fidelity: The clauses are the statements of the example on diagonals and labellings, in the model of
the hexagon. The isomorphism between CPF(W) and the labelled dissections is not in this statement.
Two sentences on orbits that cross are given in a corrected form: not all diagonals of one orbit
cross all diagonals of the other, but no face contains both. -/
theorem unitProof_EXA3ORB : UNIT_EXA3ORB := ⟨diags, refl1, refl2, rot1, rot2, rot3, kept, labellings, swap12, cycle3⟩

end EXA3ORB
