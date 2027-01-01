/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Stabuniv
public import Library.Stab.Stabunivk8
public import Library.Stab.Twk8af

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! **The closing theorem**: for every finite irreducible simply laced `W` and every orientation of its diagram, `Stab(D)/Br(D)` with the charts of the central charge is biholomorphic to `V_ℂ^reg / W`, the central charge is a period map, and `Stab(D)` is the universal covering. No cited theorem is a hypothesis. -/

/-!
## The hand proof of the closing theorem

S_i, D, Stab(D), Br(D) and V_C^reg are as in `FINAL.HEADLINE`; CS is the cluster stability space.

NOTATION. "Collection" = simple-minded collection X = (X_i), i in B: Hom(X_i, X_j[m]) = 0 for m < 0; Hom(X_i, X_j) = 0 for i not j; X_i not 0 and End(X_i) = C; each object is in some U_X(m).

U_X(m) = the class of the iterated extensions of the X_i[n], n >= m. For a stability condition s, U_s = the class of the objects with all phases >= 0; the heart of s is P_s([0,1)).

Y is in the interval of X if U_X(1) <= U_Y(0) <= U_X(0) (inclusion). Forward tilt of X at k, for a collection with Hom(X_k, X_k[1]) = 0 and dim Hom(X_j, X_k[1]) <= 1 for each j not k: X_k is replaced by X_k[1]; X_j stays if Hom(X_j, X_k[1]) = 0; if not, X_j is replaced by the object Y_j of the triangle X_k -> Y_j -> X_j -> X_k[1] whose last map is not 0.

Backward tilt of X at k, for Hom(X_k, X_k[1]) = 0 and dim Hom(X_k, X_j[1]) <= 1: X_k is replaced by X_k[-1]; X_j stays, or it is replaced by the object Y_j of the triangle X_j -> Y_j -> X_k -> X_j[1] whose last map is not 0. Each tilt undoes the other. In D the bounds hold for each reachable collection (B3, C1).

"Reachable" = obtained from S = (S_i) by finitely many tilts. H = {r exp(i pi t): r > 0, 0 <= t < 1}. v_Y(i,j) = chi(Y_i, Y_j), the Euler form; u = v_S. An object K of D is spherical if Hom(K, K[m]) is C for m = 0 and m = 3 and 0 for all other m, and for each E the composition Hom(K, E) x Hom(E, K[3]) -> Hom(K, K[3]) = C is a perfect pairing of finite-dimensional spaces. Q is an orientation of a tree, so it has no loop and no oriented circle.


PART A. GENERAL TRIANGULATED CATEGORIES. The category is triangulated with the octahedral axiom and linear over the complex numbers, and its shift functors are linear too. B is finite. D has these properties.

A1. U_X(0) gives truncation triangles and a heart; a simple tilt of a collection is a collection (if X_k has no self-extension of degree 1). If V is a class closed under extensions with U_X(1) <= V <= U_X(0) and V is not U_X(0), then some X_k is not in V, and V <= U_Y(0) for the forward tilt Y at k. U_X(0) determines X up to order.
    In the interval of X each Y_i is positive (in the heart of X) or negative (in its shift by 1). If one additive real function is positive on the members of two collections of one interval, the two have the same class U(0).

A2. For a collection X with ([X_i]) a basis of K_0 and numbers z_i in H there is exactly one stability condition s with U_s = U_X(0) and Z_s(X_i) = z_i.

A3. The mass satisfies m(E) <= m(A) + m(F) for a triangle A, E, F. So two stability conditions that have the heart of X in one window of phases, and near charges on X, are near.

A4. After a small turn the heart of s has all its phases inside an open window. So, by A2 and A3, the charges (Z(X_i))_i are local coordinates near each s with U_s = U_X(0).


PART B. THE CATEGORY D AND THE TWISTS

B1. The simple objects S_i exist, are unique up to isomorphism, form a collection, and their classes are a basis of K_0(D). dim Hom(S_i, S_j[1]) is the number of arrows from j to i, dim Hom(S_i, S_j[2]) the number from i to j, and Hom(S_i, S_j[3]) is C for i = j and 0 for i not j; Hom(S_i, S_j[m]) = 0 for m < 0 and for m > 3. All Hom spaces of D are finite-dimensional, and for given E, F only finitely many Hom(E, F[m]) are not 0. Composition gives a perfect pairing Hom(S_i, E) x Hom(E, S_i[3]) -> C. So each S_i is spherical.

B2. In the standard heart a product of two extension classes is 0. So dim Hom(E,F) - dim Hom(E,F[1]) is the Ringel form of the classes. Its quadratic form is the Tits form of the diagram, which is positive definite with integral values.

B3. So for two different members Y_i, Y_j of a spherical collection in the interval of S: dim Hom(Y_i, Y_j[1]) + dim Hom(Y_j, Y_i[1]) <= 1.

B4. THE INVERSE TWIST. Let J be the kernel of "coefficient of e_i" in the Ginzburg algebra, and G(M) = MJ. G is linear and triangulated, and G(P_j) = P_j for j not i (P_j = the projective module at j). Each path has a unique first arrow; from this G is bijective on Hom(P_j, F[n]) for F = P, I, S and shifts.
    GENERATION: let T be a set of nodes. A class of objects of D that contains 0, is closed under shifts, isomorphisms and cones, and has the S_j, j in T, has each E in D with H(E)e_k = 0 for all k not in T. The S_j are built from the P_k by finitely many cones. So G keeps D and is fully faithful on D. G(S_i) = S_i[2], and the cone of MJ -> M is built from shifts of S_i. So each object of D is isomorphic to some G(E), and G is an equivalence of D.

B5. Let Phi be a quasi-inverse of G. The inclusion MJ -> M gives a natural map E -> Phi(E). For E in D put E' = Phi(E), so E = E'J up to isomorphism. S_i is the cone of I_i -> P_i, with the elements (w, u). The argument:
    (a) For an integer n and x in E'^(-1-n) with x e_i = x and dx in E'J put beta_n(x) : S_i[n] -> E'J, (w, u) -> x w + (-1)^n dx u. It is closed of degree 0 for the differential (-1)^n D of S_i[n]. V = E'/E'J has finite-dimensional cohomology. Take finitely many homogeneous x_p whose classes are a basis of H(V), and n_p = -1 - |x_p|.
        Then for each n the beta_n(x_p) with n_p = n are a basis of Hom(S_i[n], E'J).
    (b) Let X be the finite sum of the S_i[n_p], and b : X -> E'J the sum of the beta(x_p). The map psi(s, y) = y + sum_p (-1)^(n_p) x_p u_p, s_p = (w_p, u_p), from the cone of b to E' is a quasi-isomorphism between K-projective modules, and it extends the inclusion E'J -> E'. So X -> E -> Phi(E) is a triangle with the basis property.
    So Phi is a spherical twist in S_i. A twist in S_i is a twist in each simple object at i. THIS IS THE STATEMENT twists.

B6. A linear triangulated functor with the triangles of the twist in a 3-spherical object with a perfect pairing is an equivalence, and it is determined on objects up to isomorphism. So it gives one isometry of Stab(D). Br(D) is the group that these isometries generate, and the class map Stab(D) -> Stab(D)/Br(D) is open.


PART C. TILTS ARE MUTATIONS; THE LABELLED VERTEX OF A COLLECTION

C1. The twist in Y_k sends the forward tilt of Y at k to its backward tilt, up to isomorphism of the members. With B3: each reachable Y is a collection of spherical objects, and Y = Theta(Y0) for a product Theta of twists in the S_i and their inverses and a reachable Y0 in the interval of S.

C2. For Y reachable the Euler matrix of a tilt at k is the mutation of v_Y at k, and [Y'_k] = -[Y_k], [Y'_j] = [Y_j] + max(0, v_kj) [Y_k] (forward) or [Y_j] + max(0, -v_kj) [Y_k] (backward).

C3. CLUSTER SIDE, by theorems of this library: an exchange graph with the matrix u at a vertex exists; only finitely many pairs (matrix, coordinate change) are reached by mutations; the cluster stability space CS is the disjoint union of its cells, with the charts of the source; and two labelled vertices with equal matrices and equal coordinates on one maximal cone have equal coordinates on the whole tropical space. (A labelled vertex is a vertex with a numbering of its edges by B.)
    The exchange graphs of the source are minimal, and there two such labelled vertices are equal. The Lean class TropAtlas has no minimality. So in the steps below "the same labelled vertex" means: the same matrix and the same coordinates. The proof uses only this.

C4. FINITE INTERVALS. Let f be an additive real function. On a chain of forward tilts inside the interval of Y the values of f on the members change by the rule of the mutations (C2), and this rule is linear where the values f(Y_i) are >= 0. By C3 and A1 only finitely many classes U_Z(0) occur, and each class V closed under extensions with U_Y(1) <= V <= U_Y(0) is U_Z(0) for the end Z of a chain of forward tilts from Y inside the interval.

C5. ALL HEARTS ARE REACHABLE. For each s there is N with U_S(N) <= U_s <= U_S(-N). The shifts of S are reachable up to order (C4 for V = U_S(1)). Go down from S[-N] with C4, one interval at a time: there is a reachable Y with U_s = U_Y(0). Between two shifts of S there are finitely many classes.

C6. CONFLUENCE. For two forward tilts Y1, Y2 of Y the class V = U_Y1(0) n U_Y2(0) is in the interval of Y. By C4 there are chains from both down to V, and by the linear rule and C3 the two ways give the same labelled vertex, up to the same order of the members. Fix N and take only the reachable Y with U_S(N) <= U_Y(0). From each of them a chain of forward tilts goes down to the class U_S(N), and each such chain ends, because there are finitely many classes between U_Y(0) and U_S(N) (C5). Without the window this is false: S, S[1], S[2], ... is, up to order, an infinite chain.
    So by the argument of Newman's lemma the labelled vertex a(Y) that a chain of tilts from S to Y gives does not depend on the chain; for two chains take one N that is good for all their members. If Y is numbered in another way, a(Y) is numbered in the same way. This replaces Theorem 9.1 of the source.

C7. A twist in S_b sends S to the result of two backward tilts at b, and two mutations at one place cancel. So a(Theta(Y)) = a(Y) for each product Theta of twists and inverses. Conversely, if a(Y') = a(Y) up to the order of the members, then Y' = Theta(Y) in this order for some Theta. Proof: by C1 Y = Theta1(Y1) and Y' = Theta2(Y2) with Y1, Y2 in the interval of S, and a(Y2) = a(Y1) in this order. By the linear rule (C4, C6) the members of Y1 and Y2 have equal classes in this order.
    So the additive function that is 1 on the members of Y1 is 1 on the members of Y2, and by A1 the two have one class U(0) and the same members. Their classes are a basis of K_0(D) (B1, A1), so the order is the given one. Put Theta = Theta2 Theta1^(-1).


PART D. THE MAP OMEGA; THE STATEMENT br94q

D1. For s take a reachable Y with U_s = U_Y(0) (C5), and let Omega(s) be the point of CS whose coordinates at the labelled vertex a(Y) are the charges Z_s(Y_i). They are in H, so the point is in CS. Another numbering of Y numbers a(Y) in the same way (C6) and gives the same point. So by C6 and C7 this is a map on Stab(D)/Br(D).
    It is onto: each vertex is a(Y) for the end Y of a chain of forward tilts; use A2. It is one to one: a point of CS has its coordinates in H at one vertex only; use C7 and the uniqueness in A2.

D2. THE LOCAL FORMULA. Let U_s = U_Y(0). For s' near s, U_s' = U_Y'(0) with Y' in the interval of Y (A4), and by C4 only finitely many such Y' occur. A member of Y' that is negative for Y, or that has a real charge for s', has a class made only from the Y_i whose charge for s is real. So Omega(s') is in the domain of the chart of CS at the cell of Omega(s), and by the linear rule its coordinates there are the charges Z_s'(Y_i).

D3. By A4 and D2 the map Omega on Stab(D) is, near each point, a chart of Stab(D) followed by the inverse of a chart of CS. So it is continuous and open. With D1 Omega is a homeomorphism from Stab(D)/Br(D) to CS.

D4. [Y_i] = sum_j g_ij [S_j] with g invertible over Z, and the matrix at the vertex is g u g^T (C2). With D2 and D3 this is STABFIN.BR94Q: Theorem 9.4 of Bridgeland and Ruddat, with the formula for the charges from its proof, for this category D.


PART E. Stab(D) IS SIMPLY CONNECTED; THE STATEMENTS stabSC, stabConn

E1. For a reachable Y with U = U_Y(0) let O_U be the open set of the s for which U is the class of the phases >= a for some a in (-1, 0]. By A2 and A4 the charges of the Y_i map O_U homeomorphically onto the set of the tuples that lie, together with the number 1, in one open half plane. This set is star-shaped.

E2. Let V = U_A(0) be a class of the interval of Y, A reachable. For s in O_U: U_s = V if and only if all charges Z_s(A_j) are in H. So the piece {s : U_s = V} meets O_U in the set of the tuples z of E1 for which all Z(A_j) are in H. This set is path connected: let e be the additive real function with e(A_j) = 1 for all j. For each z in the set and each small d > 0 the segment from z to the tuple (1 + sqrt(-1) d e(Y_i))_i is in the set, and so are the tuples for all d > 0, which are on one line. This gives one class t(U,V) of paths from a base point of the piece of U to a base point of the piece of V.

E3. For a forward tilt V -> V' inside the interval of U: t(U,V') = t(U,V) t(V,V'). The reason is a path of charges that goes from the piece of V into the piece of V' and stays in O_U and in O_V.

E4. Two tilts of U have their intersection in the interval of U, and chains from both lead to it (C4). So the two ways down have the same transport. Let V <= U be classes of reachable collections. By induction on the number of the classes between them, which is finite (C5), all chains of tilts from U down to V have one transport c(U,V), and it is t(U,V) if V is in the interval of U (E3). Two arbitrary classes U, V have a common lower class M = U_S(N), N large; put c(U,V) = c(U,M) c(V,M)^(-1). It does not depend on M, and c(U,V) c(V,W) = c(U,W) for all U, V, W.

E5. Put u(s) = c(U_0, U_s), followed by the path from the base point of the piece of U_s to s. Then u(y) = u(x)[p] for each path p from x to y in one O_U, and so, by subdivision, for each path p. So [p] = u(x)^(-1) u(y) depends only on the ends, and any two points are joined. So Stab(D) is simply connected (stabSC), and connected (stabConn).
   The module `Invar` has a second, direct proof that Stab(D) is connected.


PART F. FROM br94q AND stabSC TO THE CLOSING THEOREM

F1. By D4 the charges (Z(S_i))_i are, near each point, g^(-1) times a chart of CS after Omega. So they are the charts of a complex structure on Stab(D)/Br(D), and Omega is biholomorphic.

F2. The period map of the system in the claim gives a biholomorphic map from V_C^reg/W to CS for each exchange graph with the matrix of the two-coloured orientation at some vertex; in the charts of CS it is, near each point, a frame of solutions (`HOLALL`, `BRCHART`). An exchange graph with the matrix u at a vertex is one of these: mutations at sinks and sources join all orientations of a tree (VIII10C.orient_belongs). Xi is Omega followed by its inverse. The charges go to frames of solutions, because the solutions are a linear space. This is HEADLINE and UNIT_STABZ.

F3. Two stability conditions with the same charge and distance < 1 are equal (Lemma 6.4 of Bridgeland 2007, proved in STABZ). Two points of a small ball with the same class in Stab(D)/Br(D) have the same value of Omega; so by D4 they have the same charges Z(Y_i), and so the same charge, because the [Y_i] are a basis of K_0(D). So the class map is injective on small balls. Br(D) acts by isometries (B6), so one radius is good along an orbit, and Stab(D) -> Stab(D)/Br(D) is a covering.
    A path in V_C^reg gives a path in V_C^reg/W, and by Xi and the covering it lifts to Stab(D). The central charge is a local homeomorphism by A4 and D4. This is UNIT_STABCOV.

F4. An element of Br(D) with a fixed point is 1, because Stab(D) is connected and the class map is a covering. The action is linear in the charges, so it is biholomorphic. W acts freely on V_C^reg, and V_C^reg is path connected (`CLCHART`, `CLSPACE`); so the covering Stab(D) -> V_C^reg/W lifts to a covering Stab(D) -> V_C^reg. The theory of coverings and E5 give the clauses on the universal covering and on the fundamental group. This is UNIT_STABUC.
-/

section
namespace STABEND
open VIII10C.DG

/-! ### The corollaries: the former inputs, as theorems for every finite irreducible simply laced `W` and every orientation `Q` of its diagram -/
section
variable (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : VIII10C.IsOrient M)
include cs hM hs hQ

/-- **THE SPHERICAL TWISTS EXIST**: for each simple object `S` of the standard heart there is a functor `Φ` with `IsTwist S Φ` (step B5). -/
theorem twists : SKEL.K8a B := K8A.k8a (FINAL.dyn_of cs hM hs hQ)

/-- **THE COMPARISON THEOREM**: Theorem 9.4 of Bridgeland and Ruddat, with the formula for the central charge from its proof, for this category `D` (step D4). It was the one cited hypothesis of the unit STABFIN. -/
theorem br94q : STABFIN.BR94Q B := SKEL.br94q_of_twists (FINAL.dyn_of cs hM hs hQ) (twists B W M cs hM hs hQ)

/-- **`Stab(D)` IS SIMPLY CONNECTED** (Part E). It was a cited hypothesis of the unit STABUC. -/
theorem stabSC : STABUC.StabSC B := (SKEL.nodes (FINAL.dyn_of cs hM hs hQ) (twists B W M cs hM hs hQ)).sc

/-- **`Stab(D)` IS CONNECTED**, by the direct proof of the unit INVAR (node G11). It was a cited hypothesis of the unit STABUC. -/
theorem stabConn : STABUC.StabConn B := (SKEL.nodes (FINAL.dyn_of cs hM hs hQ) (twists B W M cs hM hs hQ)).g11
end

/-- **THE CLOSING THEOREM, WITHOUT ANY HYPOTHESIS.** For every finite irreducible simply laced Coxeter group `W` and every orientation of its diagram: the headline, the quotient, the covering, and all clauses on `Stab(D)`. -/
theorem unitProof_END.{w} : FINAL.HEADLINE ∧ FINAL.UNIT_STABZ ∧ FINAL.UNIT_STABCOV ∧ FINAL.UNIT_STABUC.{w} := by
  obtain ⟨h1, h2, h3, -, h5⟩ := FINAL.final_of_twists.{w} fun B _ _ _ _ hB => K8A.k8a hB
  exact ⟨h1, h2, h3, h5⟩

end STABEND
end
