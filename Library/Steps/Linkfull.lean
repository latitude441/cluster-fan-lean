/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Twrot
public import Library.Steps.Linkrank

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem same_target : TWROT.NONREALTWISTS = LINKRANK.NONREALTWISTS := rfl

/-- Source: a step towards Theorem 9.7 of the paper on the doubled fan (the ranks for the links of all
faces).

Hand proof: This is a special case of the count for all extended rotations T = R^k w delta, delta a
symmetry of the diagram that keeps the colours: the conditions that delta is not itself a rotation
of the complex, and that the pair (delta, k) is not real, are not used. The count is the theorem
`twists` below; the reason is given there.

Fidelity: The statement is weaker than `twists`. It names the case that was left after the real
rotations and after the delta that are rotations. -/
theorem nonrealtwists : LINKRANK.NONREALTWISTS := TWROT.nonrealtwists_proof
/-- Source: a step towards Theorem 9.7 of the paper on the doubled fan; it is the count for one
irreducible group with an automorphism that comes from a symmetry of the diagram.

Hand proof: Let T = R^k w delta. The map T is linear on the rays of the doubled fan, up to the
multiplication by a power of zeta, so its fixed complex is pure and Cohen-Macaulay over Z, and its
dimension is s - 1, where s is the dimension of the eigenspace of w delta for exp(2 pi i k/(h+2)).
The reduced Euler number of the fixed complex is, up to the sign, the sum over the faces that T
fixes of (-1) to the number of the T-orbits on the face. This sum is counted with the parking
functions of W, on which w delta also acts, and it is (-h-1)^s. So the reduced Euler number is
-(-h-1)^s. If the dimension of the complex is s' - 1, then s' = s.

Fidelity: The statement is on the reduced Euler number. The printed theorem is on the rank of the
top homology group; as the complex is Cohen-Macaulay, the two are equal up to the sign. -/
theorem twists : ROTLINKS.TWISTS := TWROT.count_all

/-- **the count for one component of the link, with no premise**

Source: Theorem 9.7 of the paper on the doubled fan, the number n_k for one component W_k of the
group of a face.

Hand proof: Let T = R^j u keep the face t, and let u normalise the group of the component c. If t is
empty there is one component and T is a rotation of CPF(W) with an element of W. If t is not empty,
T acts on the part of the link over c as an automorphism of CPF(W_c), and this automorphism is R_c^k
w delta with w in W_c and a symmetry delta of the diagram that keeps the colours: in rank one this
is a direct check, and in rank at least two the automorphism is of this form or of the form with a
reflection S, and the second case is excluded. The fixed complex of the part over c and the fixed
complex of this automorphism have the same faces, so the same reduced Euler number and the same
dimension, s_c - 1. The theorem `twists` for W_c gives the value -(-h_c-1)^(s_c).

Fidelity: The statement gives the reduced Euler number of one part; the printed number n_k is its
absolute value, (h_k+1)^(delta_k). It is for the map T itself, which must keep the component; for
the first power that returns, T is replaced by that power. -/
theorem onecomp : ROTLINKS.ONECOMP := LINKRANK.unitProof_LINKRANK.2.2.2.2.2.2.2.1 nonrealtwists

/-- Source: Theorem 9.7 of the paper on the doubled fan; Example 9.8 there is a case of it.

Hand proof: Let A be a face of the fixed complex of T = R^j u, let t be the union of its orbits, and
let pi be the permutation of the components of the group of t. The link of A is the join, over
representatives c of the cycles of pi, of the fixed complexes of the first return maps T^(r_c) on
the parts over c. The return map keeps t and its element normalises the group of c, so `onecomp`
gives the reduced Euler number -(-h_c-1)^(s_c). The dimensions of a join plus one add, and its
reduced Euler number is, up to the sign, the product of those of the factors. So the link is
Cohen-Macaulay, its dimension is given by dim A and by the dimension s of the fixed space of T, |A|
+ sum of s_c = s, and the rank of its top homology group is the product of the numbers
(h_c+1)^(s_c).

Fidelity: Same formula for one map T. The number s_c is defined as the dimension of the eigenspace
of the return map in the space of the component, as in print. The link splitting, the permutation
and the representatives are variables of the statement, so it holds for each choice. The last
sentence of the printed theorem (j = 0) is a separate formal statement, and the numbers of Example
9.8 are not computed here. -/
theorem linkform : ROTLINKS.LINKFORM := LINKRANK.unitProof_LINKRANK.2.2.2.2.2.2.2.2 nonrealtwists
