/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Twrot
public import Library.Steps.Rotlev
public import Library.Steps.E1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Twisted rotations for `m ≥ 2`: hand proof and fidelity

HAND PROOF. Names in brackets are lemmas of the library.

## 0. Setting and inputs

W is a finite irreducible Coxeter group with simple reflections s_i, i in B, n = |B|, V = R^B with the geometric form; the two colour classes of B are given by a colouring chi (each of the two orders of the colours is allowed);
c is the bipartite Coxeter element, h its order, m >= 1 an integer (m >= 2 from section 3 on), L = mh + 2. X = CPF^(m)(W) is the complex of the point vertices (a^c, p): a is an almost positive root, c is a colour in 1, ..., m (c = 1 for a
negative simple root), p is a point of the W-orbit of a fundamental weight; R is its rotation. delta is a permutation of B with m(delta i, delta j) = m(i, j) that keeps the colours. D is the linear map alpha_i -> alpha_(delta i) of V, phi
the automorphism s_i -> s_(delta i) of W. On vertices delta(a^c, p) = ((D a)^c, D p) [dM]. For k >= 0 and w in W let T = R^k w delta (first delta), and s(T) = dim_C { x in V_C : w D x = exp(2 pi i k/L) x }. o(F) is the number of
orbits of T on a face F with T(F) = F. chi~ is the sum of (-1)^(|A|-1) over all faces A, the empty face included.

Inputs, each proved in the library with no hypothesis:
(I1) [N3MIXED: PM, pm] The place model. The vertices of X over the labels are the pairs (place x = (t, i), point), 0 <= t < L a time, and each place x has a reflection s(x) and a weight l(x). A face is F = { [x; g l(x)] : x in C } for a
set C of places and g in W, where the ordered product P(C) of the reflections of C (time after time) lies in [1, c'] and has absolute length |C|. R adds h to the time and negates the point; a shift of the time by L is a conjugation by c on the reflections, with the sign (-1)^m on the points. So R^k adds hk = l L + A.
(I2) [TWROT: RT.TD, RT.holTD, RT.TD.sector_sumG] The sector algebra. Let G be the semidirect product of W and the automorphisms, d in G an element that acts on W by an automorphism that keeps c, the colour classes of reflections and [1, c].
Let l, r, A be natural numbers with r > 0, 2l + A = 0 mod h, 2(lr + 1) = 0 mod h, let a = (c^l d)^-1 and tau = a^-r c. Then the sum over all sequences (X_0, ..., X_(A-1)) of tau-stable sets X_j of pairwise commuting reflections of colour j, of
the products of the signs (-1)^(orbits of tau on X_j) times the number N(w d) of the cosets that are kept, is (1 - r A)^e, e = dim_C { x : w d x = exp(2 pi i (lr + 1)/(rh)) x }. The lemma does not ask rA = h + 2, so it serves for each m.
(I3) [CONJ86: C86.ncT] The parking count with an automorphism, which (I2) takes as its premise.
(I4) [FUSSFAN: cert, halves, Pr_W, Pr_R; FUSSRED: fan_rot, half_iso, cm_halves; ROTCM: traceS; F74.fanSphere] For m >= 2 there is a complete simplicial fan Xi of V_C (real dimension 2n) with rays on two copies of the vertices of X. The
ray of v = (a^c, p) in copy b is exp(pi i (m t + b)/L) p, t the slice of the label. Each copy of X is the part of Xi on the vertices of that copy; W and R on both copies keep Xi. The part of a fan that a set of linear maps keeps is a
complete fan of the common fixed space, with the sums of the rays over the atoms as rays; the complex of a complete fan is a homology sphere; if the vertices of a homology sphere of dimension N fall into two sets with induced
complexes of dimensions e, e' with e + e' <= N - 1, then both are Cohen-Macaulay over Z and e + e' = N - 1.
(I5) [ROTLEV: rchi_orbN, hom_of, whole_trace] chi~ of the orbit complex of one map T on X is minus the sum of (-1)^(o(F)) over the kept faces F. A Cohen-Macaulay complex of dimension s - 1 with chi~ = -(-mh-1)^s has free homology of rank
(mh+1)^s in degree s - 1 and none in other degrees. The trace of a vertex map on the top homology of a Cohen-Macaulay complex from the sum over its kept faces (trace formula of Hopf).

## 1. delta acts on everything [A part: face_D, fuR_D, fuAct_D, ray_D, dM_inj]

D maps simple roots to simple roots and keeps the form, so it is an isometry, D(w y) = phi(w) D(y), and D keeps the positive roots and the almost positive roots. phi permutes the reflections of one colour class, and these commute, so phi keeps
the two colour products and c. So D keeps the slice of a label, and the turn number of a vertex. The rotation R of the labels is made of the colour products and the slices, so delta R = R delta on labels and on vertices; delta keeps the
relation "compatible" of the labels, because this relation is defined by R and by the base case of the simple roots. So delta takes the faces of X to faces of X, delta w = phi(w) delta on X, and the ray of delta(v) is D of the ray of v.

## 2. The count of the kept faces [C and D part: sum_sectorsD, countQ, rchiQ]

THEOREM 1. For m >= 1 and T = R^k w delta: the sum of (-1)^(o(F)) over the faces F of X with T(F) = F, the empty face included, is (-mh - 1)^(s(T)).

2.1 The reduction to one sector. T has finite order that divides N = L ord(delta) |W| on the vertices of X [TT_order]: R^L = 1, R commutes with W and delta, (w delta)^j = w phi(w) ... phi^(j-1)(w) delta^j. There is a u prime to N such that
h (uk + L) = l L + A with r A = L for some l, r, A [N3Mixed.exists_multM]; then 2l + A = 0 mod h and 2(lr + 1) = 0 mod h. T' = T^u = R^(uk) w_u delta^u, w_u = w phi(w) ... phi^(u-1)(w), generates the same group as T. So T and T' keep the
same faces with the same orbits. The eigenvalue exp(2 pi i k/L) has the multiplicity s(T) for w D, and its u-th power has the same multiplicity for (w D)^u = w_u D^u, because (w D)^N = 1 and u is prime to N [TWN.eigT_pow]. So s(T') = s(T).
So we may take T = R^k w delta with h k = l L + A (T', delta^u, uk + L are written T, delta, k; R^L = 1).

2.2 The kept faces. delta takes the place (t, i) to the place (t, delta i), and s(delta x) = phi(s(x)) [dp]. Let F be the face of (C, g), and let q_i be the set of the reflections of the places of C with the time i. In the group G put
d = delta^-1 (so d acts on W by phi^-1) and a^-1 = c^l d. T(F) = F if and only if
  (i) C is kept by the map of the places x -> (delta x moved by R^k); in the reflections: q_(i+A) = a q_i a^-1 for i + A < L, and for i + A >= L the same with one more conjugation by c^-1 from the end of the window [tD_s0, tD_s1, FG_step];
  (ii) g^-1 w phi(g) c^l P_1 is in the parabolic subgroup of the element P(C)^-1 c, with P_1 the product of the slots 0, ..., A - 1 [fixedD].
So C is given by its first sector (q_0, ..., q_(A-1)), and each q_j is stable under tau = a^-r c [FG_stab]; each family of tau-stable sets q_0, ..., q_(A-1) of the right colours comes from exactly one C [CG, FG_CG, CG_stb, CG_FG].
The orbits of T on F are the orbits of tau on the first sector [orbit_countD]: each place reaches the first sector [to_firstD], and r steps there are the conjugation by tau^-1 [tD_lap].
The product P(C) is the product of the elements a^i P_1 a^-i, i < r, and |C| = r (|q_0| + ... + |q_(A-1)|) [CG_prod]; so the condition "P(C) in [1, c] and of length |C|" is the one of (I2) [CG_cm]. In G the condition (ii) says that
g^-1 (w delta)^-1 g (a^-1 P_1)^-1 is in that parabolic subgroup [ι_condD], with (w delta)^-1 = phi^-1(w^-1) d; the number of the cosets g with (ii) is the number N of (I2) for this element. So the sum over the kept faces is the sum of (I2)
for (w delta)^-1.

The last form of (ii) is the inverse of (ii), conjugated by a^-1 P_1. This is allowed because a^-1 P_1 commutes with P(C)^-1 c = (a^-1 P_1)^-r tau: tau commutes with a and with P_1.

2.3 The end. By (I2) and (I3) the sum is (1 - rA)^e = (-mh - 1)^e, with e the multiplicity of exp(2 pi i (lr+1)/(rh)) for (w D)^-1. Now L (lr + 1) = r (l L + A) = r h k, so (lr+1)/(rh) = k/L. So e is the multiplicity of
exp(2 pi i k/L) for (w D)^-1. This is the multiplicity of the conjugate number for w D [eigT_inv], and w D is real, so it is s(T) [TWN.eigT_conj]. QED

By (I5): chi~(orbit complex of T) = -(-mh - 1)^(s(T)) [rchiQ].

## 3. Purity, Cohen-Macaulay property, dimension [B and S part: Xi_D, cm_genS, cm_setD]

THEOREM 2. Let m >= 2, H any set of triples (k, w, delta), Y = V^E a flat, E in W, and s = dim_C { x in V_C : g x = x for g in E, w D_delta x = exp(2 pi i k/L) x for (k, w, delta) in H }. The orbit complex K of the maps of H on the part of X
over Y is pure and Cohen-Macaulay over Z, dim K = s - 1.

Proof. A face lies over Y if and only if each g in E keeps it [FUSSRED.mem_on], so K is the orbit complex on X of the maps of H and the maps (0, g, 1), g in E [on_setsD]. So take Y = V.
delta on both copies keeps the fan Xi: the facets of Xi are the pairs of facets of the two copies with a relation between a vertex of the first and a vertex of the second that is given by the time difference and by a pair of weights (u l(x), u l(y));
delta keeps the times, and D takes the pair of weights to the pair for phi(u) [Xi_D, Fa_D, LK_D]. With (I4) each T = R^k w delta on both copies takes the cones of Xi to cones, and on the rays it is the linear map
M_T = exp(-2 pi i k/L) w D [ray_T, Xi_T]. So by (I4) the orbit complex of the maps on Xi is a homology sphere of dimension 2s - 1, because the common fixed space of the maps M_T is the space of the theorem, with real dimension 2s [finrank_EP].
Each map keeps each copy, so the orbit complex of each copy is K. For a face {A_1, ..., A_t} of K the union of the A_j is a face of X, so the rays of its vertices are independent over C [FUSSRAY.face_ind]; so the sums of the rays over the A_j are
independent over C, and they lie in the common fixed space. So t <= s [card_bdS]. So the two copies have dimensions with the sum <= 2s - 2. By (I4) K is Cohen-Macaulay over Z and 2 (dim K + 1) = 2s. A Cohen-Macaulay complex is pure. QED

Clause (1) for one map: Theorem 2 with one triple and E empty, Theorem 1 and (I5) [onemap_proof].

## 4. The trace [whole_proof]

X is shellable of dimension n - 1 [FCHSIXW.shell], so it is Cohen-Macaulay. T is one-to-one on the vertices of X and takes faces to faces (section 1). So T permutes the vertices, and by (I5) the trace of T on the reduced homology of X in
degree n - 1, over Z and over Q, is (-1)^n times the sum of Theorem 1, that is (-1)^n (-mh - 1)^(s(T)). QED

## 5. One map over a flat [G part: drop_one, exists_pG, flat_one, flat_proof]

THEOREM 3. Theorem 2 for one map T = R^k w delta over a flat Y = V^E has also chi~(K) = -(-mh - 1)^s and the homology of clause (1). (w D does not have to keep Y.)

Proof. Let P be the pointwise stabilizer of Y in W, theta = 2 pi k/L.
(i) There is a p in P such that each solution z in V_C of w D p z = exp(i theta) z lies in Y_C. Take p in P with the smallest solution space. Let z be a solution that is not in Y_C. P is a conjugate of a standard parabolic subgroup, so it is
generated by reflections, and one of them, t = t_beta in P, does not fix z; so z is not orthogonal to beta. Put g = w D p, an isometry. Let g t v = exp(i theta) v. The form (x, y) on V x V is kept by g and by the multiplication by exp(i theta).
From (exp(i theta) v, exp(i theta) z) = (g t v, g z) = (t v, z) we get (v, beta)(beta, z) = 0 in the real sense, and the same for i z in place of z. The two equations in the two real numbers (beta, Re v), (beta, Im v) have the determinant
(beta, Re z)^2 + (beta, Im z)^2 > 0, so v is orthogonal to beta. So t v = v and g v = exp(i theta) v. So the solutions for p t are solutions for p, and z is not one of them. This is a contradiction to the choice of p.
(ii) Put w' = w phi(p) and T' = R^k w' delta. Then T' = R^k w delta p on X. If T' keeps a face F of X, the sum x of the rays of F is kept by M_T', so w D p x = exp(i theta) x, and x is in Y_C by (i). So q x = x for each q in E. The faces q F and F
have the same sum of rays, so q F = F, because a sum of all rays of a cone of a complete fan determines the cone [N3Mixed.fanP]. So F lies over Y. On vertices over Y the maps T and T' agree, because p fixes the points of Y.
So T keeps a face F over Y if and only if T' keeps the face F of X. So the two orbit complexes are equal: K(T over Y) = K(T' on X). Clause (1) for T' gives chi~ and the homology with s' = s(T'). By Theorem 2 for both, s - 1 = dim K = s' - 1. QED

FIDELITY. The statement in words, with the Lean names of the notions.

A. DEFINITIONS FROM THE FILES (FUSS, P1OF, R3EVEN, FUSSRAY, ROTCM)
A1. (W, S) is a finite irreducible Coxeter system of rank n >= 1 (H3, H4 and I2(p) included). V is its geometric representation: the simple roots a_i, i in B, are a basis of V, and (a_i, a_j) = -cos(pi/m_ij). A colouring gives each
   node the colour black or white, so that the simple reflections of one colour commute; both colourings of a system are allowed. c_J, c_K = the products of the black, of the white simple reflections. h = the order of c_J c_K (the
   Coxeter number). m is a whole number (the level), and L = mh + 2.
A2. LABELS. The labels of level m are the pairs (b, k), b a positive root and 1 <= k <= m, and the pairs (-a_i, 1). The rotation R of the labels: (b, k) -> (b, k + 1) for a positive root b and k < m. In each other case (b, k) -> (b', 1),
   where b' = -b if b = a_j with j black or b = -a_i with i white, and b' = c_K c_J b if not.
A3. Two labels x, y are compatible if for some q >= 0 and some i: R^q x = (-a_i, 1), and the a_i-coefficient of the root of R^q y is 0. (This is the relation of Fomin and Reading.)
A4. The fundamental weights w_i of V are given by 2 (w_i, a_j) = 1 for i = j and 0 for i not j. For a label x with the root b = sum b_i a_i let
   lambda(x) = (sum of b_j w_j over the black nodes j) - (sum of b_i w_i over the white nodes i).
A5. THE COMPLEX X = CPF^(m)(W). A vertex is a triple (b, k, y): a label (b, k) and a point y of V. The faces are the sets { (x, g lambda(x)) : x in f }, f a set of pairwise compatible labels, and ONE g in W for the whole face. The empty
   face is a face.
A6. THE MAPS w AND R. An element w of W takes the vertex (b, k, y) to (b, k, w y). The rotation R takes (b, k, y) to (R(b, k), -y) in the two cases of A2 with b' = -b, and to (R(b, k), y) in the other cases.
A7. ORBIT COMPLEX. Let Y be a finite complex and H a set of maps of its vertices. A face F of Y is invariant if T(F) = F for each T in H. The atoms are the minimal nonempty invariant faces of Y. The orbit complex O(Y, H) has the atoms as
   vertices; a set of atoms is a face if and only if its union is a face of Y.
A8. FLATS. For a set E of elements of W let V^E be the space of the points of V that each element of E fixes. X|V^E is the complex of the faces of X with all points in V^E. For E empty it is X.

B. DEFINITIONS FROM ROTHOM
B1. K is a finite simplicial complex; the empty face is a face. dim K is the largest number of vertices of a face, minus 1; so the complex {empty face} has the dimension -1. A facet is a face that is in no other face. K is pure if each
   facet has the dimension dim K. H~_i(K; Z) is the reduced simplicial homology with integer coefficients, for each integer i. K is Cohen-Macaulay over Z if H~_i(lk(t); Z) = 0 for each face t of K, the empty face included, and each
   i < dim lk(t). chi~(K) is the reduced Euler number, the sum of (-1)^(dim A) over all faces A of K, the empty face included.
B2. INDUCED MAPS. Let f be a map that permutes the vertices of K and keeps K. It acts on the chains: f_# sends the oriented face [v_0, ..., v_i] to [f v_0, ..., f v_i]. The induced map on H~_i(K; Z), or on H~_i(K; Q), sends the class of a
   cycle z to the class of the cycle f_# z. tr is the trace of a linear map.

C. DEFINITIONS OF THIS FILE
C1. delta is a permutation of the nodes with m(delta i, delta j) = m(i, j) for all i, j and with colour(delta i) = colour(i) (`Keeps`). D is the linear map of V with D a_i = a_(delta i). delta acts on vertices by
   delta(b, k, y) = (D b, k, D y) (`dM`).
C2. For a triple p = (k, w, delta), k >= 0 a whole number, w in W, let T_p = R^k w delta: first delta, then w, then k times R (`twP`). Let E(p) = { x in V_C : w D x = exp(2 pi i k/L) x }, V_C = V x C (`EigP`).
C3. For E in W and a set H of triples let E(E, H) = { x in V_C : g x = x for each g in E, and x in E(p) for each p in H } (`EP`).

D. THE THEOREMS ((W, S) is every finite irreducible Coxeter system with every colouring, m is every level >= 2, delta is every permutation of the nodes as in C1; no premise, no cited theorem)
T1 (ONE MAP). Let k >= 0, w in W, p = (k, w, delta), K = O(X, {T_p}) and s = dim_C E(p). Then
   (a) K is pure and Cohen-Macaulay over Z, and dim K = s - 1.
   (number) chi~(K) = -((-mh - 1)^s).
   (b) H~_(s-1)(K; Z) is a free abelian group of finite rank, and its rank is (mh + 1)^s. H~_i(K; Z) = 0 for each integer i other than s - 1.
T2 (THE TRACE). Let p and s be as in T1. T_p takes faces of X to faces of X and permutes the vertices of X. It induces maps on the homology of X as in B2, and its trace on H~_(n-1)(X; Z), and also on H~_(n-1)(X; Q), is
   (-1)^n (-mh - 1)^s.
T3 (ONE MAP OVER A FLAT). Let E be any set of elements of W, p as in T1, K = O(X|V^E, {T_p}) and s = dim_C E(E, {p}). Then (a), (number) and (b) hold. The map w D does not have to keep V^E.
T4 (SETS OF MAPS OVER A FLAT, WITHOUT THE EULER NUMBER). Let E be any set of elements of W, H any set of triples (each with a permutation as in C1; the permutations can be different), K = O(X|V^E, {T_p : p in H}) and
   s = dim_C E(E, H). Then K is pure and Cohen-Macaulay over Z, and dim K = s - 1.
NOT SAID. The Euler number and the rank of the homology for a set of two or more twisted maps; the level m = 1 (TWROT); traces on the homology of the orbit complexes;
permutations that exchange the colours; reducible W; links; that O(Y, H) triangulates the set of the fixed points.

Notes.
- The sign. R^k w delta is the map z -> exp(-2 pi i k/L) w D z on the rays of the fan, so its fixed vectors are the z with w D z = exp(+2 pi i k/L) z.
- T3 for E empty is T1 (V^E = V). T4 for one triple is a part of T3.
- s can be 0: then K is the complex {empty face}, of dimension -1, and the rank is 1.
- "delta is a diagram automorphism" is the condition M (delta i) (delta j) = M i j; "keeps the colours" is chi.colour (delta i) = chi.colour i. Both are used: the first for D w D^-1 in W, the second for D c = c D.
- No step of the proof uses a list of types or a computation.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace TWLEV

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY
open scoped TensorProduct

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section SDefs
variable {B : Type}

/-- **the diagram automorphism on the point vertices of `CPF^(m)(W)`**: `(a^k, p) ↦ ((δ a)^k, δ p)`, `δ` acting on `V` by `α_i ↦ α_(δ i)` -/
noncomputable def dM (δ : Equiv.Perm B) (v : FussVtx B) : FussVtx B := ⟨Finsupp.mapDomain δ v.root, v.colour, Finsupp.mapDomain δ v.pt⟩

end SDefs

/-- `δ` keeps the Coxeter matrix and the colours -/
def Keeps {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (δ : Equiv.Perm B) : Prop :=
  (∀ i i', M (δ i) (δ i') = M i i') ∧ ∀ i, χ.colour (δ i) = χ.colour i

/-- the vertex map `R^k ∘ w ∘ δ` (first `δ`) of a triple `p = (k, w, δ)` -/
noncomputable def twP {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (p : ℕ × W × Equiv.Perm B)
    (v : FUSS.FussVtx B) : FUSS.FussVtx B := rotT χ m (p.1, p.2.1) (dM p.2.2 v)

/-- the eigenspace `{ x ∈ V_ℂ : w δ x = exp(2πi k/(mh + 2)) x }` of a triple `p = (k, w, δ)` -/
noncomputable def EigP {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : ℕ × W × Equiv.Perm B) :
    Submodule ℂ (ℂ ⊗[ℝ] (B →₀ ℝ)) :=
  Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs p.2.1 : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) ∘ₗ
    (Finsupp.lmapDomain ℝ ℝ p.2.2 : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)))) (Complex.exp (2 * Real.pi * Complex.I * p.1 / ((m : ℂ) * χ.order + 2)))

/-- the space of the `x ∈ V_ℂ` with `g x = x` for each `g ∈ D` and `w δ x = exp(2πi k/(mh + 2)) x` for each `(k, w, δ) ∈ H` -/
noncomputable def EP {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (D : Set W)
    (H : Set (ℕ × W × Equiv.Perm B)) : Submodule ℂ (ℂ ⊗[ℝ] (B →₀ ℝ)) :=
  (⨅ g ∈ D, Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs g)) 1) ⊓ ⨅ p ∈ H, EigP cs χ m p

/-- let `T = R^k ∘ w ∘ δ` (first `δ`) on `CPF^(m)(W)`, let `K` be the orbit complex of `T`, and let
`s = dim_ℂ { x ∈ V_ℂ : w δ x = exp(2πi k/(mh + 2)) x }`. `K` is pure and Cohen-Macaulay over `ℤ` of dimension `s - 1`, its reduced Euler number is
`-(-mh - 1)^s`, and its reduced homology is free of rank `(mh + 1)^s` in degree `s - 1` and zero in all other degrees. -/
def TWONEMAP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ δ : Equiv.Perm B, Keeps χ δ → ∀ (k : ℕ) (w : W),
      ROTHOM.HOM (orbitS (cpfL cs χ m) {twP χ m (k, w, δ)}) (Module.finrank ℂ (EigP cs χ m (k, w, δ))) (m * χ.order)

/-- `T` takes faces of `CPF^(m)(W)` to faces; such a `γ` exists, and so
does the map that it induces. -/
def TWWHOLE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ δ : Equiv.Perm B, Keeps χ δ → ∀ (k : ℕ) (w : W),
      (∀ s ∈ cpfL cs χ m, s.image (twP χ m (k, w, δ)) ∈ cpfL cs χ m) ∧
      ROTHOM.TRACEZ (cpfL cs χ m) (twP χ m (k, w, δ)) (Fintype.card B) (Module.finrank ℂ (EigP cs χ m (k, w, δ))) (m * χ.order) ∧
      (∃ γ : Equiv.Perm (ROTHOM.Vs (cpfL cs χ m)), ∀ v, (γ v).1 = twP χ m (k, w, δ) v.1) ∧
      ∀ γ : Equiv.Perm (ROTHOM.Vs (cpfL cs χ m)), (∀ v, (γ v).1 = twP χ m (k, w, δ) v.1) →
        (∃ f, ROTHOM.IndMap (cpfL cs χ m) γ f) ∧ ∀ f, ROTHOM.IndMap (cpfL cs χ m) γ f →
          LinearMap.trace ℚ _ (f (Fintype.card B)) =
            (-1 : ℚ) ^ Fintype.card B * (-((m * χ.order : ℕ) : ℚ) - 1) ^ Module.finrank ℂ (EigP cs χ m (k, w, δ))

/-- the faces with all points in `V^D`. Now
`s = dim_ℂ { x ∈ V_ℂ : g x = x for g ∈ D, w δ x = exp(2πi k/(mh + 2)) x }`. The map `w δ` does not have to keep the flat. -/
def TWFLAT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ δ : Equiv.Perm B, Keeps χ δ → ∀ (k : ℕ) (w : W) (D : Set W),
      ROTHOM.HOM (orbitS (cpfmOn cs χ m (fixSet cs D)) {twP χ m (k, w, δ)}) (Module.finrank ℂ (EP cs χ m D {(k, w, δ)})) (m * χ.order)

/-- the orbit complex of the maps
`R^k ∘ w ∘ δ`, `(k, w, δ) ∈ H`, over `V^D` is pure and Cohen-Macaulay over `ℤ`, and its dimension is `s - 1`,
`s = dim_ℂ { x ∈ V_ℂ : g x = x for g ∈ D, w δ x = exp(2πi k/(mh + 2)) x for (k, w, δ) ∈ H }`. -/
def TWSETS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ (D : Set W) (H : Set (ℕ × W × Equiv.Perm B)), (∀ p ∈ H, Keeps χ p.2.2) →
      IsPure (orbitS (cpfmOn cs χ m (fixSet cs D)) (twP χ m '' H)) ∧ IsCM (orbitS (cpfmOn cs χ m (fixSet cs D)) (twP χ m '' H)) ∧
        dim (orbitS (cpfmOn cs χ m (fixSet cs D)) (twP χ m '' H)) = (Module.finrank ℂ (EP cs χ m D H) : ℤ) - 1

/-- the four statements -/
def UNIT_TWLEV : Prop := TWONEMAP ∧ TWWHOLE ∧ TWFLAT ∧ TWSETS

end TWLEV

/-! ## Part 1: a diagram automorphism on the complex, the labels and the rays -/

set_option maxHeartbeats 400000

namespace TWLEV

section Defs
open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY
variable {B : Type}

/-- the same on the labels -/
noncomputable def dL (δ : Equiv.Perm B) (a : (B →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ := (Finsupp.mapDomain δ a.1, a.2)

/-- `δ` on `V ⊗ ℂ = V × V` -/
noncomputable def dV (δ : Equiv.Perm B) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  LinearMap.prodMap (Finsupp.lmapDomain ℝ ℝ δ) (Finsupp.lmapDomain ℝ ℝ δ)

end Defs

section A
open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {δ : Equiv.Perm B} (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) {φ : W ≃* W}
  (hφ : ∀ i, φ (cs.simple i) = cs.simple (δ i))

local notation "σr" => F16.CoxeterSystem.geometricRepresentation
local notation "D" => Finsupp.mapDomain (M := ℝ) δ

omit [Fintype B] [DecidableEq B] in
theorem D_inj {x y : B →₀ ℝ} : D x = D y ↔ x = y := (Finsupp.mapDomain_injective δ.injective).eq_iff
theorem D_simple (i : B) : D (simpleRoot i) = simpleRoot (δ i) := Finsupp.mapDomain_single
theorem D_neg (x : B →₀ ℝ) : D (-x) = -D x := map_neg (Finsupp.lmapDomain ℝ ℝ δ) x
theorem D_smul (c : ℝ) (x : B →₀ ℝ) : D (c • x) = c • D x := map_smul (Finsupp.lmapDomain ℝ ℝ δ) c x
theorem D_app (x : B →₀ ℝ) (i : B) : D x (δ i) = x i := by
  rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]

include hδc in
theorem ex_pos (c : Bool) (x : B →₀ ℝ) : (∃ j, χ.colour j = c ∧ D x = simpleRoot j) ↔ ∃ j, χ.colour j = c ∧ x = simpleRoot j := by
  rw [δ.surjective.exists]
  refine exists_congr fun j => ?_
  rw [hδc, ← D_simple, D_inj]

include hδc in
theorem ex_neg (c : Bool) (x : B →₀ ℝ) : (∃ j, χ.colour j = c ∧ D x = -simpleRoot j) ↔ ∃ j, χ.colour j = c ∧ x = -simpleRoot j := by
  rw [δ.surjective.exists]
  refine exists_congr fun j => ?_
  rw [hδc, ← D_simple, ← D_neg, D_inj]

include hδM hδc hφ

theorem act_D (w : W) (y : B →₀ ℝ) : D (σr cs w y) = σr cs (φ w) (D y) :=
  F47.CpfDiagApi.dc_mapDomain_sigma cs χ δ hδM hδc φ.toMonoidHom hφ w y

theorem phi_prod (b : Bool) : φ (χ.prod b) = χ.prod b := by
  apply F16.Glue.geometricRepresentation_injective cs
  refine LinearMap.ext fun y => ?_
  obtain ⟨y, rfl⟩ := RT.mapDomain_surj δ y
  rw [← act_D hδM hδc hφ, F47.Shared.l0_cox cs χ δ hδM hδc]

theorem phi_alt (a b : Bool) (n : ℕ) : φ (altProd (χ.prod a) (χ.prod b) n) = altProd (χ.prod a) (χ.prod b) n := by
  induction n generalizing a b with
  | zero => exact map_one φ
  | succ n ih =>
    change φ (χ.prod a * altProd (χ.prod b) (χ.prod a) n) = χ.prod a * altProd (χ.prod b) (χ.prod a) n
    rw [map_mul, phi_prod hδM hδc hφ, ih]

theorem mem_pos (x : B →₀ ℝ) : D x ∈ positiveRoots cs ↔ x ∈ positiveRoots cs := by
  have h1 : D x ∈ roots cs ↔ x ∈ roots cs := by
    constructor
    · rintro ⟨w, i, h⟩
      refine ⟨φ.symm w, δ.symm i, ?_⟩
      rw [← D_inj (δ := δ), act_D hδM hδc hφ, D_simple, φ.apply_symm_apply, δ.apply_symm_apply]; exact h
    · rintro ⟨w, i, rfl⟩
      exact ⟨φ w, δ i, by rw [act_D hδM hδc hφ, D_simple]⟩
  have h2 : IsNonneg (D x) ↔ IsNonneg x := by
    unfold IsNonneg
    rw [δ.surjective.forall]
    exact forall_congr' fun i => by rw [D_app]
  exact and_congr h1 h2

theorem mem_aP (x : B →₀ ℝ) : D x ∈ aPos cs ↔ x ∈ aPos cs := by
  constructor
  · intro h
    have h1 : ∀ i i', M (δ.symm i) (δ.symm i') = M i i' := fun i i' => by
      rw [← hδM, δ.apply_symm_apply, δ.apply_symm_apply]
    have h2 : ∀ i, χ.colour (δ.symm i) = χ.colour i := fun i => by rw [← hδc, δ.apply_symm_apply]
    have h3 := F47.CpfDiagApi.dc_mapDomain_mem_aPos cs χ δ.symm h1 h2 h
    rw [← Finsupp.mapDomain_comp] at h3
    have e : (⇑δ.symm ∘ ⇑δ) = id := funext fun i => δ.symm_apply_apply i
    rwa [e, Finsupp.mapDomain_id] at h3
  · exact F47.CpfDiagApi.dc_mapDomain_mem_aPos cs χ δ hδM hδc

theorem inSlice_D (s : ℕ) (b : B →₀ ℝ) : InSlice χ s (D b) ↔ InSlice χ s b := by
  unfold InSlice
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [δ.surjective.exists]
  refine exists_congr fun i => ?_
  rw [hδc, ← D_simple]
  refine and_congr_right fun _ => ?_
  rw [← phi_alt hδM hδc hφ, ← act_D hδM hδc hφ, D_inj, phi_alt hδM hδc hφ]

theorem slice_D (b : B →₀ ℝ) : sliceOf χ (D b) = sliceOf χ b := by
  unfold sliceOf
  congr 1
  ext s
  exact inSlice_D hδM hδc hφ s b

theorem pos_D (m : ℕ) (a : (B →₀ ℝ) × ℕ) : pos χ m (dL δ a) = pos χ m a := by
  unfold pos dL
  simp only [ex_neg hδc, slice_D hδM hδc hφ]
  congr

theorem turns_D (m : ℕ) (v : FussVtx B) : turns χ m (dM δ v) = turns χ m v := by
  unfold turns dM
  simp only [ex_neg hδc]
  congr

theorem phase_D (m : ℕ) (v : FussVtx B) : phase χ m (dM δ v) = phase χ m v := by
  unfold phase
  rw [turns_D hδM hδc hφ]
  have := pos_D hδM hδc hφ m (v.root, v.colour)
  unfold dL at this
  unfold dM
  dsimp only at this ⊢
  rw [this]

omit [Fintype B] [DecidableEq B] [Finite W] hδM hδc hφ in
theorem dV_apply (z : (B →₀ ℝ) × (B →₀ ℝ)) : dV δ z = (D z.1, D z.2) := rfl

omit [Fintype B] [DecidableEq B] [Finite W] hδM hδc hφ in
theorem dV_rotL (θ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : dV δ (rotL B θ z) = rotL B θ (dV δ z) := by
  simp only [rotL_apply, dV_apply]
  change (Finsupp.lmapDomain ℝ ℝ δ _, Finsupp.lmapDomain ℝ ℝ δ _) = (_ • Finsupp.lmapDomain ℝ ℝ δ _ - _ • Finsupp.lmapDomain ℝ ℝ δ _, _ • Finsupp.lmapDomain ℝ ℝ δ _ + _ • Finsupp.lmapDomain ℝ ℝ δ _)
  simp only [map_sub, map_add, map_smul]

theorem ray_D (m : ℕ) (b : Bool) (v : FussVtx B) : ray χ m b (dM δ v) = dV δ (ray χ m b v) := by
  unfold ray
  rw [phase_D hδM hδc hφ, dV_rotL, dV_apply]
  congr 2

theorem fuAct_D (w : W) (v : FussVtx B) : dM δ (fuAct cs w v) = fuAct cs (φ w) (dM δ v) := by
  unfold dM fuAct
  dsimp only
  rw [act_D hδM hδc hφ]

theorem fuR_D (m : ℕ) (v : FussVtx B) : dM δ (fuR χ m v) = fuR χ m (dM δ v) := by
  have h1 := mem_pos hδM hδc hφ v.root
  have h2 := ex_pos hδc true v.root
  have h3 := ex_neg hδc false v.root
  unfold fuR
  by_cases a : v.root ∈ positiveRoots cs ∧ v.colour < m
  · rw [ite_eq_left a, ite_eq_left (show (dM δ v).root ∈ positiveRoots cs ∧ (dM δ v).colour < m from ⟨h1.2 a.1, a.2⟩)]; rfl
  · rw [ite_eq_right a, ite_eq_right (show ¬((dM δ v).root ∈ positiveRoots cs ∧ (dM δ v).colour < m) from fun h => a ⟨h1.1 h.1, h.2⟩)]
    by_cases b : (∃ j, χ.colour j = true ∧ v.root = simpleRoot j) ∨ (∃ i, χ.colour i = false ∧ v.root = -simpleRoot i)
    · rw [ite_eq_left b, ite_eq_left (show (∃ j, χ.colour j = true ∧ (dM δ v).root = simpleRoot j) ∨ (∃ i, χ.colour i = false ∧ (dM δ v).root = -simpleRoot i) from b.imp h2.2 h3.2)]
      unfold dM; dsimp only; rw [D_neg, D_neg]
    · rw [ite_eq_right b, ite_eq_right (show ¬((∃ j, χ.colour j = true ∧ (dM δ v).root = simpleRoot j) ∨ (∃ i, χ.colour i = false ∧ (dM δ v).root = -simpleRoot i)) from fun h => b (h.imp h2.1 h3.1))]
      unfold dM; dsimp only
      rw [act_D hδM hδc hφ, map_mul, phi_prod hδM hδc hφ, phi_prod hδM hδc hφ]

theorem fuR_it_D (m k : ℕ) (v : FussVtx B) : dM δ ((fuR χ m)^[k] v) = (fuR χ m)^[k] (dM δ v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, fuR_D hδM hδc hφ]

theorem rotP_D (m : ℕ) (a : (B →₀ ℝ) × ℕ) : dL δ (rotP χ m a) = rotP χ m (dL δ a) := by
  have h1 := mem_pos hδM hδc hφ a.1
  have h2 := ex_pos hδc true a.1
  have h3 := ex_neg hδc false a.1
  unfold rotP
  by_cases c : a.1 ∈ positiveRoots cs ∧ a.2 < m
  · rw [ite_eq_left c, ite_eq_left (show (dL δ a).1 ∈ positiveRoots cs ∧ (dL δ a).2 < m from ⟨h1.2 c.1, c.2⟩)]; rfl
  · rw [ite_eq_right c, ite_eq_right (show ¬((dL δ a).1 ∈ positiveRoots cs ∧ (dL δ a).2 < m) from fun h => c ⟨h1.1 h.1, h.2⟩)]
    unfold dL
    dsimp only
    congr 1
    unfold RP
    simp only [h2, h3]
    split_ifs
    · exact D_neg _
    · exact D_neg _
    · rw [act_D hδM hδc hφ, map_mul, phi_prod hδM hδc hφ, phi_prod hδM hδc hφ]

theorem rotP_it_D (m k : ℕ) (a : (B →₀ ℝ) × ℕ) : (rotP χ m)^[k] (dL δ a) = dL δ ((rotP χ m)^[k] a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← rotP_D hδM hδc hφ, ih]

theorem compat_D (m : ℕ) (a b : (B →₀ ℝ) × ℕ) : CompatP χ m (dL δ a) (dL δ b) ↔ CompatP χ m a b := by
  unfold CompatP
  refine exists_congr fun n => ?_
  rw [δ.surjective.exists]
  refine exists_congr fun i => ?_
  rw [rotP_it_D hδM hδc hφ, rotP_it_D hδM hδc hφ]
  unfold dL
  dsimp only
  rw [D_app, ← D_simple, ← D_neg, Prod.ext_iff, Prod.ext_iff]
  dsimp only
  rw [D_inj]

theorem labels_D (m : ℕ) (a : (B →₀ ℝ) × ℕ) : dL δ a ∈ labelsM cs m ↔ a ∈ labelsM cs m := by
  unfold labelsM
  simp only [Finset.mem_filter, Finset.mem_product]
  unfold dL
  dsimp only
  rw [mem_aP hδM hδc hφ, mem_pos hδM hδc hφ]

omit [Group W] [Fintype B] [DecidableEq B] [Finite W] hδM hδc hφ in
theorem dL_inj : Function.Injective (dL δ) := fun a b h => by
  unfold dL at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (D_inj.1 h1) h2

theorem gamma_D (m : ℕ) {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) : f.image (dL δ) ∈ gammaP χ m := by
  unfold gammaP at hf ⊢
  simp only [Finset.mem_filter, Finset.mem_powerset] at hf ⊢
  refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    exact (labels_D hδM hδc hφ m a').2 (hf.1 ha')
  · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    exact (compat_D hδM hδc hφ m a' b').2 (hf.2 a' ha' b' hb' fun h => hab (by rw [h]))

omit hφ in
theorem fund_D (i : B) : D (TWM.fundW M i) = TWM.fundW M (δ i) := by
  have hw : F59.IsFundWt M (fun i => (2 : ℝ) • TWM.fundW M i) := fun i j => by
    have h := HXE1Aux.weight_pair cs i (simpleRoot j)
    unfold E1.formP at h
    rw [F16.Glue.geometricForm_comm, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · unfold simpleRoot; rw [Finsupp.single_apply]
  have h := F59.BaseApi.mapDomain_fundWt cs hw δ hδM i
  change D ((2 : ℝ) • _) = _ at h
  rw [D_smul] at h
  exact smul_right_injective _ (two_ne_zero' ℝ) h

omit hφ in
theorem lam_D (x : B →₀ ℝ) : D (TWU.lamV χ x) = TWU.lamV χ (D x) := by
  unfold TWU.lamV
  rw [Finsupp.sum_fintype _ _ (fun i => by simp), Finsupp.sum_fintype _ _ (fun i => by simp), ← Equiv.sum_comp δ (fun i => (D x i * TWU.epsCol χ i) • TWM.fundW M i)]
  have h := map_sum (Finsupp.lmapDomain ℝ ℝ δ) (fun i => (x i * TWU.epsCol χ i) • TWM.fundW M i) Finset.univ
  refine h.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  change D _ = _
  rw [D_smul, fund_D hδM hδc, D_app]
  unfold TWU.epsCol
  rw [hδc]

theorem pf_D (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) : (pf χ f z).image (dM δ) = pf χ (f.image (dL δ)) (φ z) := by
  unfold pf
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun a _ => ?_
  unfold dM dL lamL
  dsimp only [Function.comp_apply]
  rw [act_D hδM hδc hφ, lam_D hδM hδc]

/-- `δ` keeps the faces of `CPF^(m)(W)` -/
theorem face_D (m : ℕ) {f : Finset (FussVtx B)} (hf : f ∈ cpfL cs χ m) : f.image (dM δ) ∈ cpfL cs χ m := by
  unfold cpfL at hf ⊢
  obtain ⟨⟨g, z⟩, hg, rfl⟩ := P1FCP.mem_image_any.mp hf
  refine P1FCP.mem_image_any.mpr ⟨(g.image (dL δ), φ z), Finset.mem_product.mpr ⟨gamma_D hδM hδc hφ m (Finset.mem_product.mp hg).1, P1FCP.mem_univ_any _⟩, ?_⟩
  exact (pf_D hδM hδc hφ g z).symm

omit [Group W] [Fintype B] [DecidableEq B] [Finite W] hδM hδc hφ in
theorem dM_inj : Function.Injective (dM δ) := fun a b h => by
  cases a; cases b
  unfold dM at h
  injection h with h1 h2 h3
  dsimp only at h1 h2 h3
  rw [D_inj.1 h1, h2, D_inj.1 h3]

theorem vert_D (m : ℕ) {v : FussVtx B} (hv : v ∈ verts (cpfL cs χ m)) : dM δ v ∈ verts (cpfL cs χ m) := by
  unfold verts at hv ⊢
  rw [Finset.mem_filter] at hv ⊢
  have h := face_D hδM hδc hφ m hv.2
  rw [Finset.image_singleton] at h
  exact ⟨Finset.mem_biUnion.2 ⟨_, h, Finset.mem_singleton_self _⟩, h⟩

end A
end TWLEV

/-! ## Part 2: places; the automorphism keeps the fan -/

set_option maxHeartbeats 800000

namespace TWLEV
open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED
open FUSSPL hiding IsPl

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Pl
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)
  {δ : Equiv.Perm Q.B} (hδM : ∀ i i', Q.M (δ i) (δ i') = Q.M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) {φ : Q.G ≃* Q.G}
  (hφ : ∀ i, φ (Q.cs.simple i) = Q.cs.simple (δ i))

local notation "XX" => P1OF.cpfL Q.cs χ m
local notation "Vx" => FUSS.FussVtx Q.B
local notation "D" => Finsupp.mapDomain (M := ℝ) δ
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

include hχ hδc in
theorem colQ (i : Q.B) : Q.chi.colour (δ i) = Q.chi.colour i := by
  rw [hχ]; change (!χ.colour (δ i)) = !χ.colour i; rw [hδc]

/-- `δ` on the places `(t, i)` -/
def dE (δ : Equiv.Perm Q.B) (x : ℤ × Q.B) : ℤ × Q.B := (x.1, δ x.2)

include hχ hδc in
theorem dE_pl {x : ℤ × Q.B} (hx : PlQ Q x) : PlQ Q (dE Q δ x) := by
  unfold PlQ dE at *; dsimp only; rw [colQ Q hχ hδc]; exact hx

include hχ hδM hδc hφ in
theorem phi_FZ (t : ℤ) : φ (FZ Q t) = FZ Q t := by
  have h := phi_prod (χ := Q.chi) hδM (colQ Q hχ hδc) hφ
  unfold FZ
  rw [map_mul, map_zpow, map_mul, h, h]
  split_ifs
  · rw [map_one]
  · rw [h]

include hχ hδM hδc in
theorem om_D (i : Q.B) : D (om Q i) = om Q (δ i) := by
  have hw : F59.IsFundWt Q.M (fun i => (2 : ℝ) • om Q i) := fun i j => by
    have h := bf_om Q j i
    change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (om Q i) = _ at h
    rw [map_smul, h, smul_eq_mul]
    split_ifs <;> norm_num
  have h := F59.BaseApi.mapDomain_fundWt Q.cs hw δ hδM i
  change D ((2 : ℝ) • _) = _ at h
  rw [D_smul] at h
  exact smul_right_injective _ (two_ne_zero' ℝ) h

include hχ hδM hδc hφ

theorem grp_D (g : Q.G) (y : Q.B →₀ ℝ) : D (grp Q g y) = grp Q (φ g) (D y) := act_D (χ := Q.chi) hδM (colQ Q hχ hδc) hφ g y

theorem dq_D (x : ℤ × Q.B) : dq Q (dE Q δ x) = D (dq Q x) := by
  unfold dq dE
  dsimp only
  rw [grp_D Q hχ hδM hδc hφ, phi_FZ Q hχ hδM hδc hφ, D_simple]

theorem lq_D (x : ℤ × Q.B) : lq Q (dE Q δ x) = D (lq Q x) := by
  unfold lq dE
  dsimp only
  rw [grp_D Q hχ hδM hδc hφ, phi_FZ Q hχ hδM hδc hφ, om_D Q hχ hδM hδc]

omit hχ hδM hδc hφ in
theorem dV_phv (N : ℕ) (n : ℤ) (y : Q.B →₀ ℝ) : dV δ (phv N n y) = phv N n (D y) := by
  unfold phv
  rw [dV_apply]
  dsimp only
  rw [D_smul, D_smul]

include hm in
/-- **`δ` on the vertices by places** -/
theorem VV_D {x : ℤ × Q.B} (hx : PlQ Q x) (g : Q.G) :
    dM δ (VV Q χ m x (grp Q g (lq Q x))) = VV Q χ m (dE Q δ x) (grp Q (φ g) (lq Q (dE Q δ x))) := by
  obtain ⟨h1, h2⟩ := VV_spec Q hχ hm hx g
  symm
  refine VV_eq Q hχ hm (vert_D hδM hδc hφ m h1) ?_
  rw [ray_D hδM hδc hφ, h2, dV_phv, grp_D Q hχ hδM hδc hφ, ← lq_D Q hχ hδM hδc hφ]; rfl

/-! ### The fan -/

/-- `δ` on the places `(t, d)`, `d` a root -/
noncomputable def dP (δ : Equiv.Perm Q.B) (x : ℤ × (Q.B →₀ ℝ)) : ℤ × (Q.B →₀ ℝ) := (x.1, Finsupp.mapDomain δ x.2)

theorem pp_D (x : ℤ × Q.B) : FUSSFAN.pp Q χ (dE Q δ x) = dP Q δ (FUSSFAN.pp Q χ x) := by
  rw [FUSSFAN.pp_eq Q hχ, FUSSFAN.pp_eq Q hχ]
  unfold dP
  dsimp only
  refine Prod.ext rfl ?_
  dsimp only
  change grp Q (Q.chi.prod true) _ = D (grp Q (Q.chi.prod true) _)
  rw [grp_D Q hχ hδM hδc hφ, phi_prod (χ := Q.chi) hδM (colQ Q hχ hδc) hφ, dq_D Q hχ hδM hδc hφ]

theorem dP_pl {x : ℤ × (Q.B →₀ ℝ)} (hx : FUSSP1.IsPl Q.cs χ x) : FUSSP1.IsPl Q.cs χ (dP Q δ x) := by
  obtain ⟨y, hy, rfl⟩ := (FUSSFAN.pl_iff Q hχ x).1 hx
  exact (FUSSFAN.pl_iff Q hχ _).2 ⟨_, dE_pl Q hχ hδc hy, (pp_D Q hχ hδM hδc hφ y).symm⟩

theorem lw_D (x : ℤ × (Q.B →₀ ℝ)) : FUSSP1.lw χ (dP Q δ x) = D (FUSSP1.lw χ x) := by
  unfold FUSSP1.lw dP
  exact (F47.Shared.l0_xv Q.cs χ δ hδM hδc x.2).symm

include hm in
theorem vq_D {x : ℤ × (Q.B →₀ ℝ)} (hx : FUSSP1.IsPl Q.cs χ x) (g : Q.G) :
    dM δ (FUSSFAN.vq Q χ m x (ρ Q.cs g (FUSSP1.lw χ x))) = FUSSFAN.vq Q χ m (dP Q δ x) (ρ Q.cs (φ g) (FUSSP1.lw χ (dP Q δ x))) := by
  obtain ⟨y, hy, rfl⟩ := (FUSSFAN.pl_iff Q hχ x).1 hx
  rw [← pp_D Q hχ hδM hδc hφ, FUSSFAN.vq_pp Q hχ hy, FUSSFAN.vq_pp Q hχ (dE_pl Q hχ hδc hy), VV_D Q hχ hm hδM hδc hφ hy, map_mul,
    phi_prod (χ := Q.chi) hδM (colQ Q hχ hδc) hφ]

include hm in
theorem LK_D {v v' : Vx} (h : FUSSFAN.LK Q.cs χ m (FUSSFAN.vq Q χ m) v v') : FUSSFAN.LK Q.cs χ m (FUSSFAN.vq Q χ m) (dM δ v) (dM δ v') := by
  obtain ⟨x, x', w, h1, h2, h3, h4, h5, rfl, rfl⟩ := h
  refine ⟨dP Q δ x, dP Q δ x', φ w, dP_pl Q hχ hδM hδc hφ h1, dP_pl Q hχ hδM hδc hφ h2, h3, h4, ?_, vq_D Q hχ hm hδM hδc hφ h1 w, vq_D Q hχ hm hδM hδc hφ h2 w⟩
  refine h5.imp id fun h => ?_
  rw [lw_D Q hχ hδM hδc hφ]
  exact (F59.BaseApi.form_mapDomain_mapDomain δ hδM _ _).trans h

theorem Fa_D {A : Finset Vx} (hA : FUSSFAN.Fa Q.cs χ m A) : FUSSFAN.Fa Q.cs χ m (A.image (dM δ)) :=
  ⟨face_D hδM hδc hφ m hA.1, by rw [Finset.card_image_of_injective _ dM_inj, hA.2]⟩

include hm in
/-- **`δ` keeps the doubled complex** -/
theorem Xi_D {c : Finset (Cop Bool Vx)} (hc : c ∈ FUSSFAN.Xi Q.cs χ m (FUSSFAN.vq Q χ m)) :
    c.image (lft fun _ => dM δ) ∈ FUSSFAN.Xi Q.cs χ m (FUSSFAN.vq Q χ m) := by
  obtain ⟨A, A', h, h1⟩ := (FUSSFAN.mem_Xi Q.cs χ).1 hc
  refine (FUSSFAN.mem_Xi Q.cs χ).2 ⟨A.image (dM δ), A'.image (dM δ), ⟨Fa_D Q hχ hδM hδc hφ h.1, Fa_D Q hχ hδM hδc hφ h.2.1, ?_⟩, ?_⟩
  · intro v hv v' hv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hv'
    exact LK_D Q hχ hm hδM hδc hφ (h.2.2 _ hu _ hu')
  · have e := FUSSFAN.im_lft (fun _ : Bool => dM δ) A A'
    rw [← e]; exact Finset.image_subset_image h1

omit hδM hδc hφ in
include hm in
/-- the concrete fan is a complete fan with the symmetries -/
theorem fanXi (h2 : 2 ≤ m) : IsFussFan Q.cs χ m (FUSSFAN.Xi Q.cs χ m (FUSSFAN.vq Q χ m)) := by
  have hV := FUSSFAN.mdl Q hχ hm
  obtain ⟨hc⟩ := FUSSFAN.cert Q.cs χ Q.irr hV h2
  have key : ∀ (T : Cop Bool Vx → Cop Bool Vx), (∀ A A', FUSSFAN.Pr Q.cs χ m (FUSSFAN.vq Q χ m) A A' →
      ∃ C C', FUSSFAN.Pr Q.cs χ m (FUSSFAN.vq Q χ m) C C' ∧ (FUSSFAN.cc A A').image T = FUSSFAN.cc C C') →
      ∀ c ∈ FUSSFAN.Xi Q.cs χ m (FUSSFAN.vq Q χ m), c.image T ∈ FUSSFAN.Xi Q.cs χ m (FUSSFAN.vq Q χ m) := fun T hT c hc => by
    obtain ⟨A, A', h, h1⟩ := (FUSSFAN.mem_Xi Q.cs χ).1 hc
    obtain ⟨C, C', h2, h3⟩ := hT A A' h
    exact (FUSSFAN.mem_Xi Q.cs χ).2 ⟨C, C', h2, h3 ▸ Finset.image_subset_image h1⟩
  refine ⟨?_, FUSSFAN.halves Q.cs χ Q.irr hV hm, fun w => key _ fun A A' h => ?_, key _ fun A A' h => ?_⟩
  · exact F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ hc
  · exact ⟨_, _, FUSSFAN.Pr_W Q.cs χ hV hm h w, FUSSFAN.im_lft _ _ _⟩
  · exact ⟨_, _, FUSSFAN.Pr_R Q.cs χ Q.irr hV hm h, FUSSFAN.im_lft _ _ _⟩

/-- the linear map of `R^k ∘ w ∘ δ` on `V ⊗ ℂ` -/
noncomputable def LL (χ : Bicolouring Q.cs) (m : ℕ) (δ : Equiv.Perm Q.B) (p : ℕ × Q.G) : ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) :=
  lin Q (-ang Q χ m p.1) p.2 ∘ₗ dV δ

omit hχ hδM hδc hφ in
theorem LL_rot (p : ℕ × Q.G) (θ : ℝ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : LL Q χ m δ p (rotL Q.B θ z) = rotL Q.B θ (LL Q χ m δ p z) := by
  unfold LL lin
  simp only [LinearMap.comp_apply]
  rw [dV_rotL, wL_rotL, rotL_comm]

include hm in
theorem ray_T (b : Bool) (p : ℕ × Q.G) {v : Vx} (hv : v ∈ verts XX) : ray χ m b (rotT χ m p (dM δ v)) = LL Q χ m δ p (ray χ m b v) := by
  rw [ray_row' Q hχ hm b p (vert_D hδM hδc hφ m hv), ray_D hδM hδc hφ]; rfl

omit hχ hδM hδc hφ in
open scoped TensorProduct in
theorem dV_thE (x : ℂ ⊗[ℝ] (Q.B →₀ ℝ)) :
    dV δ (N3Mixed.thE Q.B x) = N3Mixed.thE Q.B (LinearMap.baseChange ℂ (Finsupp.lmapDomain ℝ ℝ δ : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul c v =>
    rw [LinearMap.baseChange_tmul, N3Mixed.thE_tmul, N3Mixed.thE_tmul, dV_apply]
    exact Prod.ext (D_smul _ _) (D_smul _ _)

end Pl
end TWLEV

/-! ## Part 3: orbit complexes of sets of maps: pure, Cohen-Macaulay, dimension -/

set_option maxHeartbeats 800000

namespace TWLEV
open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED
open FUSSPL hiding IsPl

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Pl
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)
  {δ : Equiv.Perm Q.B} (hδM : ∀ i i', Q.M (δ i) (δ i') = Q.M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) {φ : Q.G ≃* Q.G}
  (hφ : ∀ i, φ (Q.cs.simple i) = Q.cs.simple (δ i))

local notation "XX" => P1OF.cpfL Q.cs χ m
local notation "Vx" => FUSS.FussVtx Q.B
local notation "D" => Finsupp.mapDomain (M := ℝ) δ
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

include hχ hδM hδc hφ

omit hδM hδc hφ in
include hm in

theorem card_bdS {𝒟 : Set ((Vx → Vx) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))))}
    (hray : ∀ d ∈ 𝒟, ∀ (b : Bool) {v : Vx}, v ∈ verts XX → ray χ m b (d.1 v) = d.2 (ray χ m b v))
    (hrot : ∀ d ∈ 𝒟, ∀ (θ : ℝ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)), d.2 (rotL Q.B θ z) = rotL Q.B θ (d.2 z))
    {S : Finset (AtomOf Vx)} (hS : S ∈ orbitS XX (Prod.fst '' 𝒟)) :
    2 * S.card ≤ Module.finrank ℝ (⨅ d ∈ 𝒟, LinearMap.ker (d.2 - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) := by
  have hcx := cpf_cx Q hχ hm
  obtain ⟨h1, h2⟩ := mem_orbitS.1 hS
  have hd := disj hcx h1
  have mem_fix : ∀ z, z ∈ (⨅ d ∈ 𝒟, LinearMap.ker (d.2 - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) ↔ ∀ d ∈ 𝒟, d.2 z = z := fun z => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Module.End.one_apply]
  let r0 : Vx → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := fun v => ray χ m false v
  let r1 : Vx → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := fun v => rotL Q.B (Real.pi / 2) (r0 v)
  have hf0 : ∀ A ∈ S, orbitSum r0 A ∈ (⨅ d ∈ 𝒟, LinearMap.ker (d.2 - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) := by
    intro A hA
    obtain ⟨hAX, -, hAT, -⟩ := mem_atomsS.1 (atom_val (h1 hA))
    rw [mem_fix]
    intro d hd'
    have hT := hAT _ ⟨d, hd', rfl⟩
    unfold orbitSum
    rw [map_sum]
    have h := Finset.sum_image (f := r0) (OrbitApi.injOn_of_image_eq hT)
    rw [hT] at h
    rw [h]
    exact Finset.sum_congr rfl fun v hv => (hray d hd' false (face_vert Q hχ hm hAX hv)).symm
  have hr1 : ∀ A : AtomOf Vx, orbitSum r1 A = rotL Q.B (Real.pi / 2) (orbitSum r0 A) := fun A => by
    unfold orbitSum; rw [map_sum]
  have hf1 : ∀ A ∈ S, orbitSum r1 A ∈ (⨅ d ∈ 𝒟, LinearMap.ker (d.2 - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) := by
    intro A hA
    rw [mem_fix]
    intro d hd'
    rw [hr1, hrot d hd', (mem_fix _).1 (hf0 A hA) d hd']
  let F : S ⊕ S → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := Sum.elim (fun A => orbitSum r0 A.1) (fun A => orbitSum r1 A.1)
  have hF : LinearIndependent ℝ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let α : AtomOf Vx → ℝ := fun A => if h : A ∈ S then c (Sum.inl ⟨A, h⟩) else 0
    let β : AtomOf Vx → ℝ := fun A => if h : A ∈ S then c (Sum.inr ⟨A, h⟩) else 0
    have hα : ∀ x : S, α x.1 = c (Sum.inl x) := fun x => by simp [α]
    have hβ : ∀ x : S, β x.1 = c (Sum.inr x) := fun x => by simp [β]
    have e1 : ∑ A ∈ S, α A • orbitSum r0 A + ∑ A ∈ S, β A • orbitSum r1 A = 0 := by
      have h := hc
      rw [Fintype.sum_sum_type] at h
      rw [← S.sum_coe_sort fun A => α A • orbitSum r0 A, ← S.sum_coe_sort fun A => β A • orbitSum r1 A, ← h]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by rw [hα]; rfl
      · exact Finset.sum_congr rfl fun x _ => by rw [hβ]; rfl
    rw [sum_cf hd α r0, sum_cf hd β r1, ← Finset.sum_coe_sort (S.biUnion AtomOf.val) (fun a => cf S α a • r0 a), ← Finset.sum_coe_sort (S.biUnion AtomOf.val) (fun a => cf S β a • r1 a)] at e1
    have h3 := Fintype.linearIndependent_iff.1 (face_ind Q hχ hm h2 false) (Sum.elim (fun v => cf S α v) (fun v => cf S β v)) (by
      rw [Fintype.sum_sum_type]; exact e1)
    have key : ∀ A ∈ S, α A = 0 ∧ β A = 0 := by
      intro A hA
      obtain ⟨v, hv⟩ := (mem_atomsS.1 (atom_val (h1 hA))).2.1
      have hvU : v ∈ S.biUnion AtomOf.val := Finset.mem_biUnion.2 ⟨A, hA, hv⟩
      have g1 := h3 (Sum.inl ⟨v, hvU⟩)
      have g2 := h3 (Sum.inr ⟨v, hvU⟩)
      rw [Sum.elim_inl, cf_eq hd α hA hv] at g1
      rw [Sum.elim_inr, cf_eq hd β hA hv] at g2
      exact ⟨g1, g2⟩
    rintro (x | x)
    · rw [← hα]; exact (key x.1 x.2).1
    · rw [← hβ]; exact (key x.1 x.2).2
  have h3 := finrank_span_eq_card hF
  have h4 : Submodule.span ℝ (Set.range F) ≤ (⨅ d ∈ 𝒟, LinearMap.ker (d.2 - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) := by
    rw [Submodule.span_le]
    rintro _ ⟨x | x, rfl⟩
    · exact hf0 x.1 x.2
    · exact hf1 x.1 x.2
  have h5 := Submodule.finrank_mono h4
  rw [h3, Fintype.card_sum, Fintype.card_coe] at h5
  omega

omit hδM hδc hφ in
include hm in

theorem cm_genS {Φ : Finset (Finset (Cop Bool Vx))} (hF : IsFussFan Q.cs χ m Φ)
    {𝒟 : Set ((Vx → Vx) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))))}
    (hray : ∀ d ∈ 𝒟, ∀ (b : Bool) {v : Vx}, v ∈ verts XX → ray χ m b (d.1 v) = d.2 (ray χ m b v))
    (hrot : ∀ d ∈ 𝒟, ∀ (θ : ℝ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)), d.2 (rotL Q.B θ z) = rotL Q.B θ (d.2 z))
    (hΦ : ∀ d ∈ 𝒟, ∀ c ∈ Φ, c.image (lft fun _ => d.1) ∈ Φ) :
    IsPure (orbitS XX (Prod.fst '' 𝒟)) ∧ IsCM (orbitS XX (Prod.fst '' 𝒟)) ∧ 2 * (dim (orbitS XX (Prod.fst '' 𝒟)) + 1) =
      (Module.finrank ℝ (⨅ d ∈ 𝒟, LinearMap.ker (d.2 - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) : ℤ) := by
  let ℋ : Set ((Cop Bool Vx → Cop Bool Vx) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) := (fun d => (lft fun _ => d.1, d.2)) '' 𝒟
  have hT := traceS hF.1 ℋ
    (by
      rintro _ ⟨d, hd, rfl⟩ c hc ⟨b, v⟩ ha
      exact hray d hd b (fan_vert Q hχ hm hF hc ha))
    (by
      rintro _ ⟨d, hd, rfl⟩ c hc
      exact hΦ d hd c hc)
  have e1 : Prod.fst '' ℋ = lft '' ((fun T (_ : Bool) => T) '' (Prod.fst '' 𝒟) : Set (Bool → Vx → Vx)) := by
    simp only [ℋ, Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = ⨅ d ∈ 𝒟, LinearMap.ker (d.2 - 1) := by
    simp only [ℋ, Set.image_image, iInf_image, top_inf_eq]
  rw [e1, e2] at hT
  have hS := F74.fanSphere _ _ (⨅ d ∈ 𝒟, LinearMap.ker (d.2 - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) _ _ hT
  have hcx := cpf_cx Q hχ hm
  have i0 := half_iso (𝒯 := ((fun T (_ : Bool) => T) '' (Prod.fst '' 𝒟) : Set (Bool → Vx → Vx))) hF.1.1 hF.2.1 hcx false
  have i1 := half_iso (𝒯 := ((fun T (_ : Bool) => T) '' (Prod.fst '' 𝒟) : Set (Bool → Vx → Vx))) hF.1.1 hF.2.1 hcx true
  have hAt : ∀ b, At b ((fun T (_ : Bool) => T) '' (Prod.fst '' 𝒟) : Set (Bool → Vx → Vx)) = Prod.fst '' 𝒟 := fun b => by
    unfold At; rw [Set.image_image, Set.image_id']
  rw [hAt] at i0 i1
  have hb : 2 * (dim (orbitS XX (Prod.fst '' 𝒟)) + 1) ≤ (Module.finrank ℝ (⨅ d ∈ 𝒟, LinearMap.ker (d.2 - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) : ℤ) := by
    have h : (orbitS XX (Prod.fst '' 𝒟)).sup Finset.card ≤ Module.finrank ℝ (⨅ d ∈ 𝒟, LinearMap.ker (d.2 - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) / 2 :=
      Finset.sup_le fun S hS => by
        have := card_bdS Q hχ hm hray hrot hS
        omega
    unfold dim
    omega
  obtain ⟨c0, -, hd⟩ := cm_halves _ _ hS _ _ (hf_cover hF.1.1 hF.2.1) (hf_disj hF.1.1 hF.2.1) _ _ i0 i1 (by omega)
  exact ⟨F10.isPure_of_isCM _ c0, c0, by omega⟩

include hm in
/-- the fan is carried to itself -/
theorem Xi_T (h2 : 2 ≤ m) (p : ℕ × Q.G) {c : Finset (Cop Bool Vx)} (hc : c ∈ FUSSFAN.Xi Q.cs χ m (FUSSFAN.vq Q χ m)) :
    c.image (lft fun _ => fun v => rotT χ m p (dM δ v)) ∈ FUSSFAN.Xi Q.cs χ m (FUSSFAN.vq Q χ m) := by
  have h := fan_rot Q (fanXi Q hχ hm h2) p (Xi_D Q hχ hm hδM hδc hφ hc)
  have e := lft_comp (fun _ : Bool => dM δ) (fun _ : Bool => rotT χ m p) c
  rw [← e]; exact h

end Pl

/-! ### sets of maps and flats -/

section Sets
open scoped TensorProduct
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

local notation "XX" => P1OF.cpfL Q.cs χ m
local notation "Vx" => FUSS.FussVtx Q.B

theorem LL_fix {δ : Equiv.Perm Q.B} (k : ℕ) (w : Q.G) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) :
    LL Q χ m δ (k, w) z = z ↔ wL Q.cs w (dV δ z) = rotL Q.B (ang Q χ m k) z := by
  unfold LL
  rw [LinearMap.comp_apply]
  unfold lin
  rw [LinearMap.comp_apply]
  constructor
  · intro h
    have h' : rotL Q.B (-ang Q χ m k) (wL Q.cs w (dV δ z)) = z := h
    conv_rhs => rw [← h']
    rw [rotL_inv]
  · intro h
    dsimp only
    rw [h, rotL_inv']

theorem mem_EigP (p : ℕ × Q.G × Equiv.Perm Q.B) (x : ℂ ⊗[ℝ] (Q.B →₀ ℝ)) :
    LL Q χ m p.2.2 (p.1, p.2.1) (N3Mixed.thE Q.B x) = N3Mixed.thE Q.B x ↔ x ∈ EigP Q.cs χ m p := by
  obtain ⟨k, w, δ⟩ := p
  have _ : Fintype Q.G := Fintype.ofFinite Q.G
  have hμ : Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2)) = Complex.exp ((ang Q χ m k : ℂ) * Complex.I) := by
    unfold ang; congr 1; push_cast; ring
  rw [LL_fix]
  unfold EigP
  dsimp only
  rw [Module.End.mem_eigenspace_iff, dV_thE Q x, hμ, ← N3Mixed.thE_w, ← N3Mixed.thE_mul, (N3Mixed.thE Q.B).injective.eq_iff, LinearMap.baseChange_comp]
  rfl

/-- the real dimension of the common fixed space is twice the complex dimension of the common eigenspace -/
theorem finrank_EP (H : Set (ℕ × Q.G × Equiv.Perm Q.B)) :
    Module.finrank ℝ (⨅ p ∈ H, LinearMap.ker (LL Q χ m p.2.2 (p.1, p.2.1) - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) =
      2 * Module.finrank ℂ (⨅ p ∈ H, EigP Q.cs χ m p : Submodule ℂ (ℂ ⊗[ℝ] (Q.B →₀ ℝ))) := by
  have e : (⨅ p ∈ H, LinearMap.ker (LL Q χ m p.2.2 (p.1, p.2.1) - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))).comap (N3Mixed.thE Q.B : ROTHOM.VC Q.B →ₗ[ℝ] _) =
      (⨅ p ∈ H, EigP Q.cs χ m p : Submodule ℂ (ℂ ⊗[ℝ] (Q.B →₀ ℝ))).restrictScalars ℝ := by
    ext x
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Module.End.one_apply]
    exact forall₂_congr fun p _ => mem_EigP Q p x
  have h1 := (LinearEquiv.ofSubmodule' (N3Mixed.thE Q.B) (⨅ p ∈ H, LinearMap.ker (LL Q χ m p.2.2 (p.1, p.2.1) - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))).finrank_eq
  rw [e] at h1
  rw [← h1]
  exact TWN.finrank_two _

theorem keeps_one : Keeps χ (1 : Equiv.Perm Q.B) := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem lmap_one {B : Type} : (Finsupp.lmapDomain ℝ ℝ (1 : Equiv.Perm B) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) = LinearMap.id := by
  ext i : 1
  exact LinearMap.ext fun a => Finsupp.mapDomain_id

theorem dM_id {B : Type} (v : FUSS.FussVtx B) : dM (1 : Equiv.Perm B) v = v := by
  obtain ⟨a, k, p⟩ := v
  exact congrArg₂ (fun a p => FUSS.FussVtx.mk a k p) Finsupp.mapDomain_id Finsupp.mapDomain_id

theorem EigP_one (g : Q.G) : EigP Q.cs χ m (0, g, 1) = Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation Q.cs g)) 1 := by
  unfold EigP
  dsimp only
  rw [lmap_one, LinearMap.comp_id]
  simp

include hχ hm in
/-- a flat is a set of maps `w` -/
theorem on_setsD (D : Set Q.G) (H : Set (ℕ × Q.G × Equiv.Perm Q.B)) : orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (twP χ m '' H) =
    orbitS XX (twP χ m '' ((fun g => ((0 : ℕ), g, (1 : Equiv.Perm Q.B))) '' D ∪ H)) := by
  rw [FUSSRED.orbitS_part (FUSSRED.mem_on Q hχ hm D)]
  congr 1
  rw [Set.image_union, Set.image_image]
  congr 1
  refine Set.image_congr fun g _ => ?_
  funext v
  unfold twP rotT
  dsimp only
  rw [dM_id]; rfl

include hχ in
/-- **sets of twisted maps over a flat: purity, Cohen-Macaulay, dimension** -/
theorem cm_setD (hm2 : 2 ≤ m) (D : Set Q.G) (H : Set (ℕ × Q.G × Equiv.Perm Q.B)) (hH : ∀ p ∈ H, Keeps χ p.2.2) :
    IsPure (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (twP χ m '' H)) ∧ IsCM (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (twP χ m '' H)) ∧
      dim (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (twP χ m '' H)) = (Module.finrank ℂ (EP Q.cs χ m D H) : ℤ) - 1 := by
  have hm : 1 ≤ m := by omega
  rw [on_setsD Q hχ hm D H]
  set H' := (fun g => ((0 : ℕ), g, (1 : Equiv.Perm Q.B))) '' D ∪ H with hH'
  have hk : ∀ p ∈ H', Keeps χ p.2.2 := by
    rintro p (⟨g, -, rfl⟩ | hp)
    · exact keeps_one Q
    · exact hH p hp
  have hφ : ∀ p ∈ H', ∃ φ : Q.G ≃* Q.G, ∀ i, φ (Q.cs.simple i) = Q.cs.simple (p.2.2 i) := fun p hp =>
    (letI : Fintype Q.G := Fintype.ofFinite Q.G; RT.exists_phi Q.cs (hk p hp).1)
  have h := cm_genS Q hχ hm (fanXi Q hχ hm hm2) (𝒟 := (fun p => (twP χ m p, LL Q χ m p.2.2 (p.1, p.2.1))) '' H')
    (by
      rintro _ ⟨p, hp, rfl⟩ b v hv
      obtain ⟨φ, h⟩ := hφ p hp
      exact ray_T Q hχ hm (hk p hp).1 (hk p hp).2 h b (p.1, p.2.1) hv)
    (by rintro _ ⟨p, hp, rfl⟩ θ z; exact LL_rot Q (p.1, p.2.1) θ z)
    (by
      rintro _ ⟨p, hp, rfl⟩ c hc
      obtain ⟨φ, h⟩ := hφ p hp
      exact Xi_T Q hχ hm (hk p hp).1 (hk p hp).2 h hm2 (p.1, p.2.1) hc)
  rw [Set.image_image] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  have e : (⨅ d ∈ (fun p => (twP χ m p, LL Q χ m p.2.2 (p.1, p.2.1))) '' H', LinearMap.ker (d.2 - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) =
      ⨅ p ∈ H', LinearMap.ker (LL Q χ m p.2.2 (p.1, p.2.1) - 1) := by rw [iInf_image]
  have e2 : (⨅ p ∈ H', EigP Q.cs χ m p : Submodule ℂ (ℂ ⊗[ℝ] (Q.B →₀ ℝ))) = EP Q.cs χ m D H := by
    unfold EP
    rw [hH', iInf_union, iInf_image]
    congr 1
    exact iInf_congr fun g => iInf_congr fun _ => EigP_one Q g
  rw [e, finrank_EP, e2] at h3
  push_cast at h3
  have h3' : 2 * (dim (orbitS XX (twP χ m '' H')) + 1) = 2 * (Module.finrank ℂ (EP Q.cs χ m D H) : ℤ) := h3
  omega

end Sets
end TWLEV

/-! ## Part 4: the count of the kept faces as a sum over the first sectors, in an extension of W -/

set_option maxHeartbeats 800000

namespace TWLEV
open Finset F1 F16 F48 RT Conj86 N3Mixed
open scoped Classical

section Sec
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]
local notation "σr" => F16.CoxeterSystem.geometricRepresentation
local notation "bf" => F16.CoxeterMatrix.geometricForm

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {Γ : Type} [Group Γ] [Fintype Γ]

/-- a map `dm` of the vertices that acts on the places by `de`: the time is kept, the reflections go by the inverse of the automorphism of `S` -/
structure DP (p : PM cs χ m) (S : TD cs χ Γ) (dm : FUSS.FussVtx B → FUSS.FussVtx B) (de : ℤ × B → ℤ × B) : Prop where
  P : ∀ x, p.P x → p.P (de x)
  t : ∀ x, (de x).1 = x.1
  s : ∀ x, p.P x → p.s (de x) = S.φ.symm (p.s x)
  V : ∀ x, p.P x → ∀ g : W, dm (p.V x (σr cs g (p.ll x))) = p.V (de x) (σr cs (S.φ.symm g) (p.ll (de x)))

/-- the vertex map `R^k ∘ w ∘ dm` -/
noncomputable def TT (χ : Bicolouring cs) (m : ℕ) (dm : FUSS.FussVtx B → FUSS.FussVtx B) (k : ℕ) (w : W) (v : FUSS.FussVtx B) : FUSS.FussVtx B :=
  FUSSRAY.rotT χ m (k, w) (dm v)

/-- the map on the places -/
noncomputable def tD (p : PM cs χ m) (de : ℤ × B → ℤ × B) (k l A : ℕ) (x : ℤ × B) : ℤ × B := p.th k l A (de x)

/-- the reflection of a place, in the extension -/
noncomputable def sG (p : PM cs χ m) (S : TD cs χ Γ) (x : ℤ × B) : Γ := S.ι (p.s x)

/-- the reflections in one slot, in the extension -/
noncomputable def FG (p : PM cs χ m) (S : TD cs χ Γ) (C : Finset (ℤ × B)) (i : ℕ) : Finset Γ := (p.FP C i).image S.ι

/-- a finite set of places that the map keeps -/
def StbD (p : PM cs χ m) (de : ℤ × B → ℤ × B) (k l A : ℕ) (C : Finset (ℤ × B)) : Prop := ∀ x ∈ C, tD p de k l A x ∈ C

variable {p : PM cs χ m} {S : TD cs χ Γ} {dm : FUSS.FussVtx B → FUSS.FussVtx B} {de : ℤ × B → ℤ × B} (H : DP p S dm de)
  {k l r A : ℕ} {a τ : Γ} {C : Finset (ℤ × B)}

theorem mem_FG {i : ℕ} {t : Γ} : t ∈ FG p S C i ↔ ∃ x ∈ C, x.1 = (i : ℤ) ∧ sG p S x = t := by
  unfold FG sG
  rw [mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; obtain ⟨x, h1, h2, rfl⟩ := (PM.mem_FP p).1 hs; exact ⟨x, h1, h2, rfl⟩
  · rintro ⟨x, h1, h2, rfl⟩; exact ⟨_, (PM.mem_FP p).2 ⟨x, h1, h2, rfl⟩, rfl⟩

include H

theorem de_win {x : ℤ × B} (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) :
    p.P (de x) ∧ 0 ≤ (de x).1 ∧ (de x).1 < (m : ℤ) * χ.order + 2 := ⟨H.P x hx.1, by rw [H.t]; exact hx.2⟩

theorem tD_t (Sc : SecM χ.order m k l r A) {x : ℤ × B} (hx : p.P x) :
    (tD p de k l A x).1 = if x.1 + A < (m : ℤ) * χ.order + 2 then x.1 + A else x.1 + A - ((m : ℤ) * χ.order + 2) := by
  unfold tD; rw [PM.th_t p Sc (H.P x hx), H.t]

theorem tD_win (Sc : SecM χ.order m k l r A) {x : ℤ × B} (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) :
    p.P (tD p de k l A x) ∧ 0 ≤ (tD p de k l A x).1 ∧ (tD p de k l A x).1 < (m : ℤ) * χ.order + 2 :=
  PM.th_win p Sc (de_win H hx)

theorem tD_P (Sc : SecM χ.order m k l r A) {x : ℤ × B} (hx : p.P x) : p.P (tD p de k l A x) := PM.th_P p Sc (H.P x hx)

theorem tD_s0 (ha : S.IsA l a) {x : ℤ × B} (hx : p.P x) (h : x.1 + A < (m : ℤ) * χ.order + 2) :
    sG p S (tD p de k l A x) = a * sG p S x * a⁻¹ := by
  have h1 : S.φ.symm (cox χ) = cox χ := by rw [MulEquiv.symm_apply_eq, S.φc]
  unfold sG tD
  rw [PM.th_s p (H.P x hx), H.t, H.s x hx, ha.conj]
  unfold PM.lap
  rw [if_pos h, map_mul S.φ.symm, map_mul S.φ.symm, map_inv S.φ.symm, map_pow S.φ.symm, h1]

theorem tD_s1 (ha : S.IsA l a) {x : ℤ × B} (hx : p.P x) (h : ¬ x.1 + A < (m : ℤ) * χ.order + 2) :
    sG p S (tD p de k l A x) = (S.ι (cox χ))⁻¹ * (a * sG p S x * a⁻¹) * S.ι (cox χ) := by
  have h1 : S.φ.symm (cox χ) = cox χ := by rw [MulEquiv.symm_apply_eq, S.φc]
  unfold sG tD
  rw [PM.th_s p (H.P x hx), H.t, H.s x hx, ha.conj]
  unfold PM.lap
  rw [if_neg h, map_mul S.φ.symm, map_mul S.φ.symm, map_inv S.φ.symm, map_pow S.φ.symm, h1, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [pow_succ]; group

theorem tD_inj (Sc : SecM χ.order m k l r A) {x y : ℤ × B} (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2)
    (hy : p.P y ∧ 0 ≤ y.1 ∧ y.1 < (m : ℤ) * χ.order + 2) (h : tD p de k l A x = tD p de k l A y) : x = y := by
  have h1 := PM.th_inj p Sc (de_win H hx) (de_win H hy) h
  refine p.s_inj x y hx.1 hy.1 (by rw [← H.t x, ← H.t y, h1]) ?_
  have h2 : p.s (de x) = p.s (de y) := by rw [h1]
  rw [H.s x hx.1, H.s y hy.1] at h2
  exact S.φ.symm.injective h2

theorem TT_V {x : ℤ × B} (hx : p.P x) (g w : W) :
    TT χ m dm k w (p.V x (σr cs g (p.ll x))) =
      p.V (tD p de k l A x) (σr cs (w * S.φ.symm g * cox χ ^ PM.lap m χ.order l A x.1) (p.ll (tD p de k l A x))) := by
  unfold TT
  rw [H.V x hx, PM.T_V p (l := l) (A := A) (H.P x hx), H.t]; rfl

theorem stbD_img (Sc : SecM χ.order m k l r A) (hC : p.Win C) (h : StbD p de k l A C) : C.image (tD p de k l A) = C := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact h x hx
  · rw [card_image_of_injOn fun x hx y hy hxy => tD_inj H Sc (hC x hx) (hC y hy) hxy]

/-- **the fixed faces** -/
theorem fixedD (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (Sc : SecM χ.order m k l r A) (hC : p.Win C) (hc : p.Cm C) (g w : W) :
    (p.Fc C g).image (TT χ m dm k w) = p.Fc C g ↔
      StbD p de k l A C ∧ g⁻¹ * (w * S.φ.symm g) * (cox χ ^ l * PP (fun i => pi (p.FP C i)) A) ∈ Par cs ((p.q C)⁻¹ * cox χ) := by
  set Bi := cox χ ^ l * PP (fun i => pi (p.FP C i)) A with hBi
  set z := w * S.φ.symm g with hz
  have hpt : ∀ y : B →₀ ℝ, σr cs (g⁻¹ * z * Bi) y = y ↔ σr cs (z * Bi) y = σr cs g y := by
    intro y
    rw [show g⁻¹ * z * Bi = g⁻¹ * (z * Bi) by group, F16.Glue.geometricRepresentation_mul_apply cs g⁻¹]
    constructor
    · intro h; conv_rhs => rw [← h]
      rw [F16.Glue.geometricRepresentation_apply_inv_apply]
    · intro h; rw [h, F16.Glue.geometricRepresentation_inv_apply_apply]
  have hB : ∀ x ∈ C, tD p de k l A x ∈ C → σr cs (z * Bi) (p.ll (tD p de k l A x)) =
      σr cs (z * cox χ ^ PM.lap m χ.order l A x.1) (p.ll (tD p de k l A x)) := by
    intro x hx hy
    have h := PM.lap_act hL h2 Sc hC hc (de_win H (hC x hx)) hy
    rw [H.t] at h
    rw [F16.Glue.geometricRepresentation_mul_apply]
    refine (congrArg _ h).trans ?_
    rw [← F16.Glue.geometricRepresentation_mul_apply]; rfl
  rw [PM.stab hL h2 hC hc]
  constructor
  · intro h
    have key : ∀ x ∈ C, tD p de k l A x ∈ C ∧ σr cs (z * cox χ ^ PM.lap m χ.order l A x.1) (p.ll (tD p de k l A x)) = σr cs g (p.ll (tD p de k l A x)) := by
      intro x hx
      have h1 : TT χ m dm k w (p.V x (σr cs g (p.ll x))) ∈ p.Fc C g := by
        rw [← h]; exact mem_image_of_mem _ (mem_image_of_mem _ hx)
      rw [TT_V H (l := l) (A := A) (hC x hx).1] at h1
      obtain ⟨y, hy, h3⟩ := mem_image.1 h1
      obtain ⟨h4, h5⟩ := (PM.V_win p (hC y hy) (tD_win H Sc (hC x hx)) _ _).1 h3
      rw [← h4]; rw [← h4] at h5; exact ⟨hy, h5⟩
    refine ⟨fun x hx => (key x hx).1, fun y hy => ?_⟩
    rw [← stbD_img H Sc hC (fun x hx => (key x hx).1), mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hpt, hB x hx (key x hx).1, (key x hx).2]
  · rintro ⟨h1, h3⟩
    have hT : ∀ x ∈ C, TT χ m dm k w (p.V x (σr cs g (p.ll x))) = p.V (tD p de k l A x) (σr cs g (p.ll (tD p de k l A x))) := by
      intro x hx
      rw [TT_V H (l := l) (A := A) (hC x hx).1, ← hz, ← hB x hx (h1 x hx), (hpt _).1 (h3 _ (h1 x hx))]
    unfold PM.Fc
    rw [image_image]
    conv_rhs => rw [← stbD_img H Sc hC h1, image_image]
    exact image_congr fun x hx => hT x hx

theorem TT_fix (Sc : SecM χ.order m k l r A) (hC : p.Win C) {g w : W}
    (h : (p.Fc C g).image (TT χ m dm k w) = p.Fc C g) {x : ℤ × B} (hx : x ∈ C) :
    TT χ m dm k w (p.V x (σr cs g (p.ll x))) = p.V (tD p de k l A x) (σr cs g (p.ll (tD p de k l A x))) := by
  have h1 : TT χ m dm k w (p.V x (σr cs g (p.ll x))) ∈ p.Fc C g := by
    rw [← h]; exact mem_image_of_mem _ (mem_image_of_mem _ hx)
  rw [TT_V H (l := l) (A := A) (hC x hx).1] at h1 ⊢
  obtain ⟨y, hy, h3⟩ := mem_image.1 h1
  obtain ⟨h4, h5⟩ := (PM.V_win p (hC y hy) (tD_win H Sc (hC x hx)) _ _).1 h3
  rw [← h3, h4]

/-! ### The orbits on a fixed face -/

omit H in
theorem orbG_conj (τ t : Γ) : orb τ (τ * t * τ⁻¹) = orb τ t := orb_eq (mem_orb.2 ⟨1, by rw [pow_one]⟩)

omit H in
theorem pow_r' {r' : ℕ} (hr' : r = r' + 1) (hτ : a ^ r = S.ι (cox χ) * τ⁻¹) : a ^ r' = a⁻¹ * S.ι (cox χ) * τ⁻¹ := by
  rw [mul_assoc, ← hτ, hr', pow_succ']; group

/-- the invariant of an orbit -/
noncomputable def IvD (p : PM cs χ m) (S : TD cs χ Γ) (a τ : Γ) (A : ℕ) (x : ℤ × B) : ℕ × Finset Γ :=
  (x.1.toNat % A, orb τ ((a ^ (x.1.toNat / A))⁻¹ * sG p S x * a ^ (x.1.toNat / A)))

theorem Iv_tD (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) (hτ : a ^ r = S.ι (cox χ) * τ⁻¹) {x : ℤ × B}
    (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) :
    IvD p S a τ A (tD p de k l A x) = IvD p S a τ A x := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x.1 = n := ⟨x.1.toNat, (Int.toNat_of_nonneg hx.2.1).symm⟩
  have hA := Sc.hA
  have hrA : (r : ℤ) * A = (m : ℤ) * χ.order + 2 := by exact_mod_cast Sc.hrA
  have hnL : n < r * A := by rw [Sc.hrA]; have := hx.2.2; rw [hn] at this; exact_mod_cast this
  unfold IvD
  by_cases h : x.1 + A < (m : ℤ) * χ.order + 2
  · rw [tD_s0 H ha hx.1 h, tD_t H Sc hx.1, if_pos h, hn, show ((n : ℤ) + A) = ((n + A : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast, Int.toNat_natCast,
      Nat.add_mod_right, Nat.add_div_right _ hA]
    congr 2
    rw [pow_succ']; group
  · rw [tD_s1 H ha hx.1 h, tD_t H Sc hx.1, if_neg h]
    rw [hn] at h ⊢
    have h3 : r * A ≤ n + A := by zify; rw [hrA]; omega
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := Sc.hr; omega⟩
    have h4 : r' * A ≤ n := by rw [hr', Nat.succ_mul] at h3; omega
    have h5 : n - r' * A < A := by rw [hr', Nat.succ_mul] at hnL; omega
    have e1 : ((n : ℤ) + A - ((m : ℤ) * χ.order + 2)) = ((n - r' * A : ℕ) : ℤ) := by
      rw [← hrA, hr', Nat.cast_sub h4]; push_cast; ring
    obtain ⟨j, hj⟩ : ∃ j, n = j + r' * A := ⟨n - r' * A, by omega⟩
    have hj' : j < A := by omega
    rw [e1, Int.toNat_natCast, Int.toNat_natCast, hj, Nat.add_sub_cancel, Nat.mod_eq_of_lt hj', Nat.div_eq_of_lt hj',
      Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hj', zero_add]
    congr 1
    rw [← orbG_conj τ ((a ^ 0)⁻¹ * _ * _), pow_r' hr' hτ]
    congr 1
    rw [pow_zero]; group

/-- each place reaches the first sector -/
theorem to_firstD (Sc : SecM χ.order m k l r A) (hC : p.Win C) (h : StbD p de k l A C) (N : ℕ) : ∀ x ∈ C, (m : ℤ) * χ.order + 2 - x.1 ≤ N →
    ∃ n, (tD p de k l A)^[n] x ∈ C ∧ ((tD p de k l A)^[n] x).1 < A := by
  have hA := Sc.hA
  induction N with
  | zero => intro x hx hN; have := (hC x hx).2.2; push_cast at hN; omega
  | succ N ih =>
    intro x hx hN
    have h1 := tD_t H Sc (hC x hx).1
    split_ifs at h1 with h2
    · obtain ⟨n, h3, h4⟩ := ih _ (h x hx) (by rw [h1]; push_cast at hN; omega)
      exact ⟨n + 1, by rwa [Function.iterate_succ_apply], by rwa [Function.iterate_succ_apply]⟩
    · exact ⟨1, h x hx, by rw [Function.iterate_one, h1]; have := (hC x hx).2.2; omega⟩

theorem tD_steps (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) {x : ℤ × B} (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) (hA' : x.1 < A) (n : ℕ) (hn : n < r) :
    (p.P ((tD p de k l A)^[n] x) ∧ ((tD p de k l A)^[n] x).1 = x.1 + n * A) ∧
      sG p S ((tD p de k l A)^[n] x) = a ^ n * sG p S x * (a ^ n)⁻¹ := by
  have hrA : (r : ℤ) * A = (m : ℤ) * χ.order + 2 := by exact_mod_cast Sc.hrA
  induction n with
  | zero => exact ⟨⟨hx.1, by simp⟩, by simp⟩
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih (by omega)
    have h4 : x.1 + n * A + A < (m : ℤ) * χ.order + 2 := by
      rw [← hrA]
      have : ((n : ℤ) + 1 + 1) * A ≤ r * A := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
      nlinarith
    rw [Function.iterate_succ_apply', tD_s0 H ha h1 (by rw [h2]; exact h4), tD_t H Sc h1, h2, h3, if_pos h4]
    refine ⟨⟨tD_P H Sc h1, by push_cast; ring⟩, ?_⟩
    rw [pow_succ']; group

theorem tD_lap (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) (hτ : a ^ r = S.ι (cox χ) * τ⁻¹) {x : ℤ × B}
    (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) (hA' : x.1 < A) (n : ℕ) :
    (p.P ((tD p de k l A)^[r * n] x) ∧ ((tD p de k l A)^[r * n] x).1 = x.1) ∧
      sG p S ((tD p de k l A)^[r * n] x) = (τ ^ n)⁻¹ * sG p S x * τ ^ n := by
  have hrA : (r : ℤ) * A = (m : ℤ) * χ.order + 2 := by exact_mod_cast Sc.hrA
  induction n with
  | zero => exact ⟨⟨hx.1, rfl⟩, by simp⟩
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := Sc.hr; omega⟩
    set y := (tD p de k l A)^[r * n] x with hy
    have hy' : p.P y ∧ 0 ≤ y.1 ∧ y.1 < (m : ℤ) * χ.order + 2 := ⟨h1, by rw [h2]; exact hx.2.1, by rw [h2]; exact hx.2.2⟩
    obtain ⟨⟨h4, h5⟩, h6⟩ := tD_steps H Sc ha hy' (by rw [h2]; exact hA') r' (by omega)
    have e : (tD p de k l A)^[r * (n + 1)] x = tD p de k l A ((tD p de k l A)^[r'] y) := by
      rw [hy, ← Function.iterate_add_apply, ← Function.iterate_succ_apply' (tD p de k l A)]; congr 2; rw [hr', Nat.succ_eq_add_one]; ring
    have h7 : ¬ (y.1 + r' * A + A < (m : ℤ) * χ.order + 2) := by
      rw [← hrA, hr', h2]; push_cast; have := hx.2.1; nlinarith
    rw [e, tD_s1 H ha h4 (by rw [h5]; exact h7), tD_t H Sc h4, h5, h6, if_neg h7]
    refine ⟨⟨tD_P H Sc h4, by rw [← hrA, hr', h2]; push_cast; ring⟩, ?_⟩
    rw [h3, pow_r' hr' hτ, pow_succ]
    group

/-- **the number of the orbits on a fixed face** -/
theorem orbit_countD (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) (hτ : a ^ r = S.ι (cox χ) * τ⁻¹)
    (hC : p.Win C) (hc : p.Cm C) {g w : W} (h : (p.Fc C g).image (TT χ m dm k w) = p.Fc C g) :
    orbN (TT χ m dm k w) (p.Fc C g) = ∑ j : Fin A, ((FG p S C j).image (orb τ)).card := by
  have hst := ((fixedD H hL h2 Sc hC hc g w).1 h).1
  have him : @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (tD p de k l A) C = C := by
    convert stbD_img H Sc hC hst
  have hA := Sc.hA
  have hAL : (A : ℤ) ≤ (m : ℤ) * χ.order + 2 := by exact_mod_cast Sc.leL
  unfold PM.Fc
  rw [orbN_img him (PM.Fc_inj hC g) (fun x hx => TT_fix H Sc hC h hx)]
  have hIn : ∀ n, ∀ x ∈ C, IvD p S a τ A ((tD p de k l A)^[n] x) = IvD p S a τ A x := by
    intro n x hx
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Iv_tD H Sc ha hτ (hC _ (it_mem him n hx)), ih]
  have hI0 : ∀ x ∈ C, x.1 < A → IvD p S a τ A x = (x.1.toNat, orb τ (sG p S x)) := by
    intro x hx h3
    have h4 := (hC x hx).2.1
    have h5 : x.1.toNat < A := by omega
    unfold IvD; rw [Nat.mod_eq_of_lt h5, Nat.div_eq_of_lt h5]; simp
  rw [orbN_inv him (IvD p S a τ A) (fun x hx => Iv_tD H Sc ha hτ (hC x hx))]
  · have e : C.image (IvD p S a τ A) = (univ : Finset (Fin A)).biUnion fun j => ((FG p S C j).image (orb τ)).image fun O => ((j : ℕ), O) := by
      ext ⟨i, O⟩
      simp only [mem_image, mem_biUnion, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨x, hx, h3⟩
        obtain ⟨n, h4, h5⟩ := to_firstD H Sc hC hst _ x hx (Int.self_le_toNat _)
        rw [← hIn n x hx, hI0 _ h4 h5, Prod.mk.injEq] at h3
        have h6 := (hC _ h4).2.1
        have h7 : ((tD p de k l A)^[n] x).1.toNat < A := by omega
        exact ⟨⟨_, h7⟩, _, ⟨_, mem_FG.2 ⟨_, h4, (Int.toNat_of_nonneg h6).symm, rfl⟩, h3.2⟩, h3.1, rfl⟩
      · rintro ⟨j, O', ⟨t, ht, rfl⟩, rfl, rfl⟩
        obtain ⟨x, hx, h3, rfl⟩ := mem_FG.1 ht
        have h4 := j.2
        exact ⟨x, hx, by rw [hI0 x hx (by rw [h3]; exact_mod_cast h4), h3, Int.toNat_natCast]⟩
    refine Eq.trans ?_ ((congrArg Finset.card e).trans ?_)
    · congr!
    rw [card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => card_image_of_injective _ fun O O' h => (Prod.mk.inj h).2
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨O, _, rfl⟩ := mem_image.mp hx
      obtain ⟨O', _, h⟩ := mem_image.mp hy
      exact hij (Fin.ext (Prod.mk.inj h).1.symm)
  · intro x hx y hy hxy
    obtain ⟨n, h3, h4⟩ := to_firstD H Sc hC hst _ x hx (Int.self_le_toNat _)
    obtain ⟨n', h3', h4'⟩ := to_firstD H Sc hC hst _ y hy (Int.self_le_toNat _)
    rw [← hIn n x hx, ← hIn n' y hy, hI0 _ h3 h4, hI0 _ h3' h4', Prod.mk.injEq] at hxy
    set x1 := (tD p de k l A)^[n] x with hx1
    set y1 := (tD p de k l A)^[n'] y with hy1
    have ht : x1.1 = y1.1 := by have := (hC _ h3).2.1; have := (hC _ h3').2.1; omega
    have hs : sG p S x1 ∈ orb τ (sG p S y1) := by rw [← hxy.2]; exact self_mem_orb _
    obtain ⟨b, hb⟩ := mem_orb.1 hs
    obtain ⟨⟨h5, h6⟩, h7⟩ := tD_lap H Sc ha hτ (hC _ h3) h4 b
    have h8 : (tD p de k l A)^[r * b] x1 = y1 := by
      refine p.s_inj _ _ h5 (hC _ h3').1 (h6.trans ht) (S.inj (h7.trans ?_))
      rw [hb]; change _ = sG p S y1; group
    refine reach_trans ⟨n, hx1.symm⟩ (reach_trans ⟨r * b, h8⟩ (reach_symm him hy ⟨n', hy1.symm⟩))

/-! ### The families of a stable set of places -/

theorem FG_step (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) (hC : p.Win C) (h : StbD p de k l A C) {i : ℕ} (hi : i + A < m * χ.order + 2) :
    FG p S C (i + A) = (FG p S C i).image fun t => a * t * a⁻¹ := by
  have hi' : (i : ℤ) + A < (m : ℤ) * χ.order + 2 := by exact_mod_cast hi
  have hA := Sc.hA
  ext t
  rw [mem_FG, mem_image]
  constructor
  · rintro ⟨y, hy, h1, rfl⟩
    rw [← stbD_img H Sc hC h, mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have h3 := tD_t H Sc (hC x hx).1
    have h4 : x.1 = i := by
      rw [h3] at h1; push_cast at h1
      have := (hC x hx).2.2
      split_ifs at h1 <;> omega
    exact ⟨sG p S x, mem_FG.2 ⟨x, hx, h4, rfl⟩, (tD_s0 H ha (hC x hx).1 (by rw [h4]; exact hi')).symm⟩
  · rintro ⟨_, ht, rfl⟩
    obtain ⟨x, hx, h1, rfl⟩ := mem_FG.1 ht
    refine ⟨_, h x hx, ?_, tD_s0 H ha (hC x hx).1 (by rw [h1]; exact hi')⟩
    rw [tD_t H Sc (hC x hx).1, h1, if_pos hi']; push_cast; rfl

theorem FG_EG (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) (hC : p.Win C) (h : StbD p de k l A C) {i : ℕ} (hi : i < m * χ.order + 2) :
    FG p S C i = EG a A (FG p S C) i := by
  have key : ∀ n, ∀ j < A, j + n * A < m * χ.order + 2 → FG p S C (j + n * A) = EG a A (FG p S C) (j + n * A) := by
    intro n j hj
    induction n with
    | zero => intro _; rw [zero_mul, add_zero, EG_lt hj]
    | succ n ih =>
      intro h1
      rw [Nat.succ_mul, ← add_assoc] at h1 ⊢
      rw [FG_step H Sc ha hC h h1, ih (by omega), EG_add Sc.hA]
  have := key (i / A) (i % A) (Nat.mod_lt _ Sc.hA) (by rwa [mul_comm (i / A), Nat.mod_add_div])
  rwa [mul_comm (i / A), Nat.mod_add_div] at this

theorem FG_stab (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) (hτ : a ^ r = S.ι (cox χ) * τ⁻¹) (hC : p.Win C) (h : StbD p de k l A C) {i : ℕ} (hi : i < A) :
    Stab τ (FG p S C i) := by
  have h1 : (FG p S C i).image (fun t => τ⁻¹ * t * τ⁻¹⁻¹) = FG p S C i := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ (conj_inj τ⁻¹)])
    intro t ht
    obtain ⟨t', ht', rfl⟩ := mem_image.1 ht
    obtain ⟨x, hx, h3, rfl⟩ := mem_FG.1 ht'
    have him : @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (tD p de k l A) C = C := by
      convert stbD_img H Sc hC h
    obtain ⟨⟨h4, h5⟩, h6⟩ := tD_lap H Sc ha hτ (hC x hx) (by rw [h3]; exact_mod_cast hi) 1
    refine mem_FG.2 ⟨_, it_mem him (r * 1) hx, h5.trans h3, ?_⟩
    rw [h6, pow_one, inv_inv]
  intro t ht
  rw [← h1, mem_image] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  rwa [show τ * (τ⁻¹ * u * τ⁻¹⁻¹) * τ⁻¹ = u by group]

/-! ### The set of places of a family -/

omit H

theorem FG_sub (hC : p.Win C) (i : ℕ) : FG p S C i ⊆ S.TG i := image_subset_image (PM.FP_sub hC i)

/-- the places of the window whose reflections are in the extended family -/
noncomputable def CG (p : PM cs χ m) (S : TD cs χ Γ) (a : Γ) (A : ℕ) (X : ℕ → Finset Γ) : Finset (ℤ × B) :=
  ((Icc (0 : ℤ) ((m : ℤ) * χ.order + 1)) ×ˢ univ).filter fun x => p.P x ∧ sG p S x ∈ EG a A X x.1.toNat

theorem mem_CG {X : ℕ → Finset Γ} {x : ℤ × B} : x ∈ CG p S a A X ↔ (p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) ∧ sG p S x ∈ EG a A X x.1.toNat := by
  unfold CG
  rw [mem_filter, mem_product, mem_Icc, and_iff_left (mem_univ _)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h3, h1, by omega⟩, h4⟩
  · rintro ⟨⟨h3, h1, h2⟩, h4⟩; exact ⟨⟨h1, by omega⟩, h3, h4⟩

theorem CG_win (X : ℕ → Finset Γ) : p.Win (CG p S a A X) := fun _ hx => (mem_CG.1 hx).1

include H in
theorem CG_FG (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) (hC : p.Win C) (h : StbD p de k l A C) {X : ℕ → Finset Γ} (hX : ∀ i < A, X i = FG p S C i) :
    CG p S a A X = C := by
  have hE : ∀ i, EG a A X i = EG a A (FG p S C) i := fun i => by unfold EG; rw [hX _ (Nat.mod_lt _ Sc.hA)]
  ext x
  rw [mem_CG]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : x.1.toNat < m * χ.order + 2 := by zify; rw [Int.toNat_of_nonneg h1.2.1]; exact h1.2.2
    rw [hE, ← FG_EG H Sc ha hC h h3] at h2
    obtain ⟨y, hy, h4, h5⟩ := mem_FG.1 h2
    rw [Int.toNat_of_nonneg h1.2.1] at h4
    rw [← p.s_inj y x (hC y hy).1 h1.1 h4 (S.inj h5)]; exact hy
  · intro hx
    have h1 := hC x hx
    have h3 : x.1.toNat < m * χ.order + 2 := by zify; rw [Int.toNat_of_nonneg h1.2.1]; exact h1.2.2
    refine ⟨h1, ?_⟩
    rw [hE, ← FG_EG H Sc ha hC h h3]
    exact mem_FG.2 ⟨x, hx, (Int.toNat_of_nonneg h1.2.1).symm, rfl⟩

theorem EG_subG (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) {X : ℕ → Finset Γ} (hX : ∀ i < A, X i ⊆ S.TG i) (i : ℕ) :
    EG a A X i ⊆ S.TG i := by
  have key : ∀ n, ∀ i < A, EG a A X (i + n * A) ⊆ S.TG (i + n * A) := by
    intro n i hi
    induction n with
    | zero => rw [zero_mul, add_zero, EG_lt hi]; exact hX i hi
    | succ n ih =>
      rw [Nat.succ_mul, ← add_assoc, EG_add Sc.hA, ← ha.TG_a hL h2 Sc.modA]; exact image_subset_image ih
  have := key (i / A) (i % A) (Nat.mod_lt _ Sc.hA)
  rwa [mul_comm (i / A), Nat.mod_add_div] at this

theorem FG_CG (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) {X : ℕ → Finset Γ} (hX : ∀ i < A, X i ⊆ S.TG i) {i : ℕ}
    (hi : i < m * χ.order + 2) : FG p S (CG p S a A X) i = EG a A X i := by
  ext t
  rw [mem_FG]
  constructor
  · rintro ⟨x, hx, h1, rfl⟩
    have := (mem_CG.1 hx).2; rwa [h1, Int.toNat_natCast] at this
  · intro ht
    obtain ⟨s, hs, hst⟩ := mem_image.1 (EG_subG hL h2 Sc ha hX i ht)
    obtain ⟨x, h1, h3, h4⟩ := p.s_sur i s hs
    have h5 : sG p S x = t := (congrArg S.ι h4).trans hst
    exact ⟨x, mem_CG.2 ⟨⟨h1, by rw [h3]; positivity, by rw [h3]; exact_mod_cast hi⟩, by rw [h3, Int.toNat_natCast, h5]; exact ht⟩, h3, h5⟩

include H in
theorem CG_stb (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) (hτ : a ^ r = S.ι (cox χ) * τ⁻¹) {X : ℕ → Finset Γ} (hX : ∀ i < A, Stab τ (X i)) :
    StbD p de k l A (CG p S a A X) := by
  intro x hx
  obtain ⟨h1, h2⟩ := mem_CG.1 hx
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x.1 = n := ⟨x.1.toNat, (Int.toNat_of_nonneg h1.2.1).symm⟩
  have hA := Sc.hA
  have hrA : (r : ℤ) * A = (m : ℤ) * χ.order + 2 := by exact_mod_cast Sc.hrA
  have hnL : n < r * A := by rw [Sc.hrA]; have := h1.2.2; rw [hn] at this; exact_mod_cast this
  refine mem_CG.2 ⟨tD_win H Sc h1, ?_⟩
  rw [hn, Int.toNat_natCast] at h2
  by_cases h : x.1 + A < (m : ℤ) * χ.order + 2
  · rw [tD_s0 H ha h1.1 h, tD_t H Sc h1.1, if_pos h, hn, show ((n : ℤ) + A) = ((n + A : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast, EG_add hA]
    exact mem_image.2 ⟨_, h2, rfl⟩
  · rw [tD_s1 H ha h1.1 h, tD_t H Sc h1.1, if_neg h]
    rw [hn] at h ⊢
    have h3 : r * A ≤ n + A := by zify; rw [hrA]; omega
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := Sc.hr; omega⟩
    have h4 : r' * A ≤ n := by rw [hr', Nat.succ_mul] at h3; omega
    obtain ⟨j, hj⟩ : ∃ j, n = j + r' * A := ⟨n - r' * A, by omega⟩
    have hj' : j < A := by rw [hr', Nat.succ_mul] at hnL; omega
    have e1 : ((n : ℤ) + A - ((m : ℤ) * χ.order + 2)) = (j : ℤ) := by rw [← hrA, hr', hj]; push_cast; ring
    rw [e1, Int.toNat_natCast, EG_lt hj']
    rw [hj, EG_mul hA X hj'] at h2
    obtain ⟨t, ht, h5⟩ := mem_image.1 h2
    rw [← h5]
    have hst := (stab_iff _ _).1 (hX j hj')
    rw [← hst] at ht
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
    convert hu using 1
    rw [pow_r' hr' hτ]
    group

theorem PP_FG (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hC : p.Win C) (n : ℕ) :
    PP (fun i => pi (FG p S C i)) n = S.ι (PP (fun i => pi (p.FP C i)) n) := by
  rw [PP_map]
  exact PP_congr fun i _ => pi_map S.ι S.inj fun s hs t ht => slice_comm hL h2 i s (PM.FP_sub hC i hs) t (PM.FP_sub hC i ht)

/-- the products of the set of places of a first sector -/
theorem CG_prod (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) {X : Fin A → Finset Γ} (hX : ∀ j : Fin A, X j ⊆ S.TG j) :
    S.ι (PP (fun i => pi (p.FP (CG p S a A (XN X)) i)) A) = rpr (fun j => pi (X j)) ∧
      S.ι (p.q (CG p S a A (XN X))) = qprod a r (rpr fun j => pi (X j)) ∧
        (CG p S a A (XN X)).card = r * ∑ j, (X j).card := by
  have hAL := Sc.leL
  have hXN : ∀ i < A, XN X i ⊆ S.TG i := fun i hi => by rw [XN_lt hi]; exact hX ⟨i, hi⟩
  have hF : ∀ i < m * χ.order + 2, FG p S (CG p S a A (XN X)) i = EG a A (XN X) i := fun i hi => FG_CG hL h2 Sc ha hXN hi
  have hW := CG_win (p := p) (S := S) (a := a) (A := A) (XN X)
  have hper : ∀ i, RT.pi (EG a A (XN X) (i + A)) = a * RT.pi (EG a A (XN X) i) * a⁻¹ := by
    intro i
    rw [EG_add Sc.hA]
    exact pi_conj _ (fun s hs t ht => (S.isSliceG hL h2 1 i).comm s (EG_subG hL h2 Sc ha hXN i hs) t (EG_subG hL h2 Sc ha hXN i ht)) _
  have e1 : PP (fun i => pi (EG a A (XN X) i)) A = rpr (fun j => pi (X j)) :=
    (rpr_eq_PP _ _ fun i => by rw [EG_lt i.2, XN_lt i.2]).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← PP_FG hL h2 hW, ← e1]; exact PP_congr fun i hi => by rw [hF i (by omega)]
  · unfold PM.q; rw [← PP_FG hL h2 hW, ← e1, ← PP_per hper, Sc.hrA]; exact PP_congr fun i hi => by rw [hF i hi]
  · have hc : ∀ i < m * χ.order + 2, (p.FP (CG p S a A (XN X)) i).card = (EG a A (XN X) i).card := fun i hi => by
      rw [← hF i hi]; unfold FG; rw [card_image_of_injective _ S.inj]
    have h3 : ∀ n : ℕ, n ≤ m * χ.order + 2 → ((CG p S a A (XN X)).filter fun x => x.1 < (n : ℤ)).card = ∑ i ∈ range n, (EG a A (XN X) i).card := by
      intro n hn
      induction n with
      | zero =>
        rw [range_zero, sum_empty, card_eq_zero, filter_eq_empty_iff]
        intro x hx; have := (hW x hx).2.1; push_cast; omega
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih (by omega), ← hc n (by omega), PM.FP_card hW, ← card_union_of_disjoint]
        · congr 1; ext x; simp only [mem_union, mem_filter]; push_cast
          constructor
          · rintro ⟨h, h'⟩
            rcases (show x.1 = n ∨ x.1 < n by omega) with h2 | h2
            · exact Or.inr ⟨h, h2⟩
            · exact Or.inl ⟨h, h2⟩
          · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> exact ⟨h, by omega⟩
        · rw [disjoint_filter]; intro x _ h1 h2; omega
    have h4 := h3 _ le_rfl
    rw [filter_eq_self.2 (fun x hx => by have := (hW x hx).2.2; push_cast; exact this)] at h4
    rw [h4, ← Sc.hrA]
    have h1 : ∀ n : ℕ, ∑ i ∈ range (n * A), (EG a A (XN X) i).card = n * ∑ j, (X j).card := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range (fun i => (EG a A (XN X) (n * A + i)).card)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_comm (n * A), EG_mul Sc.hA _ j.2, card_image_of_injective _ (conj_inj _), XN_lt j.2]
    exact h1 r

theorem CG_cm (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) {X : Fin A → Finset Γ} (hX : ∀ j : Fin A, X j ⊆ S.TG j) :
    p.Cm (CG p S a A (XN X)) ↔
      ∑ j, (X j).card = S.len (rpr fun j => pi (X j)) ∧
        S.len (qprod a r (rpr fun j => pi (X j))) = r * S.len (rpr fun j => pi (X j)) ∧
        S.len (qprod a r (rpr fun j => pi (X j))) + S.len ((qprod a r (rpr fun j => pi (X j)))⁻¹ * S.ι (cox χ)) = S.len (S.ι (cox χ)) := by
  obtain ⟨_, e2, e3⟩ := CG_prod (p := p) hL h2 Sc ha hX
  have hlen : ∑ j, S.len (pi (X j)) = ∑ j, (X j).card := Finset.sum_congr rfl fun j _ => (S.isSliceG hL h2 1 j).len _ (hX j)
  have hiff := len_iffG S.len S.lconj S.tri S.l_one (S.ι (cox χ)) (a := a) Sc.hr (fun j => pi (X j))
  rw [hlen] at hiff
  rw [PM.cm_iff hL h2 (CG_win _), e3, ← hiff, RlApi.absLe_iff, ← S.lι, ← S.lι, ← S.lι, map_mul, map_inv, e2]
  constructor
  · rintro ⟨h3, h4⟩; rw [← h4]; exact h3
  · intro h
    obtain ⟨h3, h4, h5⟩ := hiff.mp h
    exact ⟨h5, by rw [h3, h4]⟩

/-- the condition for a fixed coset, in the extension -/
theorem ι_condD (ha : S.IsA l a) (g w P : W) {x : W} (hcomm : Commute (a⁻¹ * S.ι P) (S.ι x)) :
    g⁻¹ * (w * S.φ.symm g) * (cox χ ^ l * P) ∈ Par cs x ↔ (S.ι g)⁻¹ * (S.ι (S.φ w⁻¹) * S.d) * S.ι g * (a⁻¹ * S.ι P)⁻¹ ∈ S.PG x := by
  rw [← Subgroup.inv_mem_iff, ha.norm hcomm]
  have e : a⁻¹ * S.ι P * S.ι (g⁻¹ * (w * S.φ.symm g) * (cox χ ^ l * P))⁻¹ * (a⁻¹ * S.ι P)⁻¹ =
      (S.ι g)⁻¹ * (S.ι (S.φ w⁻¹) * S.d) * S.ι g * (a⁻¹ * S.ι P)⁻¹ := by
    congr 1
    rw [← S.dι, map_inv, map_mul, map_mul, map_mul, map_mul, map_inv, S.symm_ι, ← ha.dc, map_inv]
    group
  rw [e]

include H in
/-- **the signed count of the fixed faces is the sum over the first sectors** -/
theorem sum_sectorsD (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (Sc : SecM χ.order m k l r A) (ha : S.IsA l a) (hτ : a ^ r = S.ι (cox χ) * τ⁻¹) (w : W) :
    ∑ f ∈ (P1OF.cpfL cs χ m).filter (fun f => f.image (TT χ m dm k w) = f), (-1 : ℚ) ^ orbN (TT χ m dm k w) f =
      ∑ X ∈ Fintype.piFinset (fun j : Fin A => Ss τ (S.TG j)),
        (∏ j, sg τ (X j)) * (if ∑ j, (X j).card = S.len (rpr fun j => pi (X j)) then
          S.NG a r (S.ι (S.φ w⁻¹) * S.d) (rpr fun j => pi (X j)) else 0) := by
  set T := TT χ m dm k w with hT
  set FF := (P1OF.cpfL cs χ m).filter (fun f => f.image T = f) with hFF
  have hdata : ∀ f ∈ FF, ∃ (C : Finset (ℤ × B)) (g : W), p.Win C ∧ p.Cm C ∧ f = p.Fc C g ∧ StbD p de k l A C := by
    intro f hf
    obtain ⟨h1, h3⟩ := mem_filter.1 hf
    obtain ⟨C, g, hC, hc, rfl⟩ := (p.faces f).1 h1
    exact ⟨C, g, hC, hc, rfl, ((fixedD H hL h2 Sc hC hc g w).1 h3).1⟩
  have huniq : ∀ (C C' : Finset (ℤ × B)) (g g' : W), p.Win C → p.Win C' → p.Fc C g = p.Fc C' g' → C ⊆ C' := by
    intro C C' g g' hC hC' h x hx
    have : p.V x (σr cs g (p.ll x)) ∈ p.Fc C' g' := by rw [← h]; exact mem_image_of_mem _ hx
    obtain ⟨y, hy, h3⟩ := mem_image.1 this
    rw [← ((PM.V_win p (hC' y hy) (hC x hx) _ _).1 h3).1]; exact hy
  have hCf : ∀ f, ∃ C : Finset (ℤ × B), f ∈ FF → p.Win C ∧ p.Cm C ∧ StbD p de k l A C ∧ ∃ g, f = p.Fc C g := by
    intro f
    by_cases hf : f ∈ FF
    · obtain ⟨C, g, h1, h3, h4, h5⟩ := hdata f hf; exact ⟨C, fun _ => ⟨h1, h3, h5, g, h4⟩⟩
    · exact ⟨∅, fun h => absurd h hf⟩
  choose cC hcC using hCf
  let ph : Finset (FUSS.FussVtx B) → Fin A → Finset Γ := fun f j => FG p S (cC f) j
  have hmaps : ∀ f ∈ FF, ph f ∈ Fintype.piFinset (fun j : Fin A => Ss τ (S.TG j)) := by
    intro f hf
    obtain ⟨h1, _, h4, _⟩ := hcC f hf
    rw [Fintype.mem_piFinset]
    intro j
    rw [Ss, mem_filter, mem_powerset]
    exact ⟨FG_sub h1 j, FG_stab H Sc ha hτ h1 h4 j.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [Fintype.mem_piFinset] at hX
  have hX' : ∀ j, X j ⊆ S.TG j ∧ Stab τ (X j) := fun j => by have := hX j; rwa [Ss, mem_filter, mem_powerset] at this
  obtain ⟨e1, e2, _⟩ := CG_prod (p := p) hL h2 Sc ha fun j => (hX' j).1
  have hΓ := CG_cm (p := p) hL h2 Sc ha fun j => (hX' j).1
  set C := CG p S a A (XN X) with hC
  set P := rpr (fun j => pi (X j)) with hP
  have hW : p.Win C := CG_win _
  have hst : StbD p de k l A C := CG_stb H Sc ha hτ fun i hi => by rw [XN_lt hi]; exact (hX' _).2
  have hAL := Sc.leL
  have hFL : ∀ j : Fin A, FG p S C j = X j := fun j => by
    rw [hC, FG_CG hL h2 Sc ha (fun i hi => by rw [XN_lt hi]; exact (hX' _).1) (by have := j.2; omega), EG_lt j.2, XN_lt j.2]
  have hback : ∀ f ∈ FF, ph f = X → p.Cm C ∧ ∃ u, f = p.Fc C u := by
    intro f hf hfX
    obtain ⟨h1, h3, h4, u, h5⟩ := hcC f hf
    have : C = cC f := CG_FG H Sc ha h1 h4 fun i hi => by rw [XN_lt hi, ← hfX]
    rw [this]; exact ⟨h3, u, h5⟩
  by_cases hG : p.Cm C
  · have hG' := hΓ.mp hG
    rw [if_pos hG'.1]
    unfold TD.NG
    rw [if_pos hG'.2]
    set x := (p.q C)⁻¹ * cox χ with hx
    have hxl : S.lf ((qprod a r P)⁻¹ * S.ι (cox χ)) = x := by rw [← e2, ← map_inv, ← map_mul, S.lf_ι]
    rw [hxl]
    set U : Finset W := univ.filter fun u => (S.ι u)⁻¹ * (S.ι (S.φ w⁻¹) * S.d) * S.ι u * (a⁻¹ * P)⁻¹ ∈ S.PG x with hU
    have hPτ : τ * P * τ⁻¹ = P := by
      rw [hP, ← rpr_conj]; congr 1; funext j
      rw [← pi_conj (X j) (fun s hs t ht => (S.isSliceG hL h2 τ j).comm s ((hX' j).1 hs) t ((hX' j).1 ht)) τ, (stab_iff τ _).1 (hX' j).2]
    have hcomm : Commute (a⁻¹ * S.ι (PP (fun i => pi (p.FP C i)) A)) (S.ι x) := by
      rw [e1, hx, map_mul, map_inv, e2]
      exact mult_commG ha.comm hτ hPτ
    have hfixu : ∀ u, (p.Fc C u).image T = p.Fc C u ↔ u ∈ U := by
      intro u
      rw [fixedD H hL h2 Sc hW hG u w, ι_condD ha u w _ hcomm, e1, hU, mem_filter, and_iff_right hst, and_iff_right (mem_univ _)]
    have hPh : ∀ u v, p.Fc C v = p.Fc C u ↔ u⁻¹ * v ∈ Par cs x := by
      intro u v
      have h5 := PM.stab hL h2 hW hG (u⁻¹ * v)
      rw [h5]
      have hpt : ∀ y : B →₀ ℝ, σr cs (u⁻¹ * v) y = y ↔ σr cs v y = σr cs u y := by
        intro y
        rw [F16.Glue.geometricRepresentation_mul_apply]
        constructor
        · intro h; conv_rhs => rw [← h]
          rw [F16.Glue.geometricRepresentation_apply_inv_apply]
        · intro h; rw [h, F16.Glue.geometricRepresentation_inv_apply_apply]
      constructor
      · intro h y hy
        rw [hpt]
        have h6 : p.V y (σr cs v (p.ll y)) ∈ p.Fc C u := by rw [← h]; exact mem_image_of_mem _ hy
        obtain ⟨z, hz, h7⟩ := mem_image.1 h6
        obtain ⟨h8, h9⟩ := (PM.V_win p (hW z hz) (hW y hy) _ _).1 h7
        rw [h9, h8]
      · intro h
        exact image_congr fun y hy => congrArg (p.V y) ((hpt _).1 (h y hy))
    have hset : FF.filter (fun f => ph f = X) = U.image (p.Fc C) := by
      ext f
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨_, u, rfl⟩ := hback f h3 h4
        exact ⟨u, (hfixu u).mp (mem_filter.mp h3).2, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have h3 : p.Fc C u ∈ FF := mem_filter.2 ⟨(p.faces _).2 ⟨C, u, hW, hG, rfl⟩, (hfixu u).2 hu⟩
        refine ⟨h3, ?_⟩
        obtain ⟨h4, _, _, u', h5⟩ := hcC _ h3
        have h6 : cC (p.Fc C u) = C := subset_antisymm (huniq _ _ _ _ h4 hW h5.symm) (huniq _ _ _ _ hW h4 h5)
        funext j
        change FG p S (cC (p.Fc C u)) j = X j
        rw [h6, hFL]
    have hval : ∀ f ∈ U.image (p.Fc C), (-1 : ℚ) ^ orbN T f = ∏ j, sg τ (X j) := by
      intro f hf
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hf
      rw [orbit_countD H hL h2 Sc ha hτ hW hG ((hfixu u).mpr hu), ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hFL]; rfl
    have hcount := card_coset (Par cs x) U (p.Fc C) (fun u _ v => hPh u v) (by
      intro u hu v hv
      rw [← hfixu] at hu ⊢
      rw [(hPh u v).mpr hv]; exact hu)
    have hne : (Nat.card (Par cs x) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hfc : S.cnt (S.ι (S.φ w⁻¹) * S.d) (a⁻¹ * P) x = U.card := by unfold TD.cnt; rw [hU]
    rw [hset, Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm, hfc, hcount]
    congr 1
    push_cast
    rw [mul_div_assoc, div_self hne, mul_one]
    congr!
  · have hset : FF.filter (fun f => ph f = X) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs h; exact hG (hback s hs h).1
    rw [hset, sum_empty]
    symm
    apply mul_eq_zero_of_right
    split_ifs with h
    · unfold TD.NG; rw [if_neg fun h' => hG (hΓ.mpr ⟨h, h'⟩)]
    · rfl

end Sec
end TWLEV

/-! ## Part 5: the count and the reduced Euler number -/

set_option maxHeartbeats 800000

namespace TWLEV
open F1 F16 F18 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

theorem fix_congr' {X : Type} [DecidableEq X] {T T' : X → X} {f : Finset X} {u n : ℕ} (hu : ∀ v ∈ f, T' v = T^[u] v) (hn : ∀ v ∈ f, T v = T'^[n] v) :
    f.image T = f ↔ f.image T' = f := by
  have h := N3Mixed.fix_congr hu hn
  convert h

theorem orb_pow' {X : Type} [DecidableEq X] {T T' : X → X} {f : Finset X} {u n : ℕ} (hu : ∀ v ∈ f, T' v = T^[u] v) (hn : ∀ v ∈ f, T v = T'^[n] v)
    (h : f.image T = f) : N3Mixed.orbN T f = N3Mixed.orbN T' f :=
  N3Mixed.orb_pow hu hn (by convert h)

section Gen
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem fuR_act (w : W) (v : FussVtx B) : fuAct cs w (fuR χ m v) = fuR χ m (fuAct cs w v) := by
  unfold fuR fuAct; dsimp only; split_ifs <;> simp

theorem fuR_it_act (w : W) (k : ℕ) (v : FussVtx B) : fuAct cs w ((fuR χ m)^[k] v) = (fuR χ m)^[k] (fuAct cs w v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, fuR_act]

theorem fuAct_mul (w w' : W) (v : FussVtx B) : fuAct cs w (fuAct cs w' v) = fuAct cs (w * w') v := by
  unfold fuAct; dsimp only; rw [F16.Glue.geometricRepresentation_mul_apply]

theorem dM_one (v : FussVtx B) : dM (1 : Equiv.Perm B) v = v := by
  unfold dM
  rw [Equiv.Perm.coe_one, Finsupp.mapDomain_id, Finsupp.mapDomain_id]

theorem dM_mul (δ δ' : Equiv.Perm B) (v : FussVtx B) : dM δ (dM δ' v) = dM (δ * δ') v := by
  unfold dM
  dsimp only
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl

/-- the inverse of a real map: the eigenspaces at the inverse numbers -/
theorem eigT_inv {T T' : Module.End ℝ (B →₀ ℝ)} (h1 : T * T' = 1) (h2 : T' * T = 1) {μ : ℂ} (hμ : μ ≠ 0) : C86.eigT T' μ = C86.eigT T μ⁻¹ := by
  have key : ∀ (T T' : Module.End ℝ (B →₀ ℝ)), T * T' = 1 → ∀ {μ : ℂ}, μ ≠ 0 →
      Module.End.eigenspace (LinearMap.baseChange ℂ T') μ ≤ Module.End.eigenspace (LinearMap.baseChange ℂ T) μ⁻¹ := by
    intro T T' h μ hμ x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have h3 : LinearMap.baseChange ℂ T (LinearMap.baseChange ℂ T' x) = x := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have h4 : T ∘ₗ T' = LinearMap.id := h
      rw [h4, LinearMap.baseChange_id]; rfl
    rw [hx, map_smul] at h3
    rw [eq_inv_smul_iff₀ hμ]; exact h3
  have h : Module.End.eigenspace (LinearMap.baseChange ℂ T') μ = Module.End.eigenspace (LinearMap.baseChange ℂ T) μ⁻¹ :=
    le_antisymm (key T T' h1 hμ) (by have := key T' T h2 (inv_ne_zero hμ); rwa [inv_inv] at this)
  unfold C86.eigT
  rw [h]

end Gen

section Q
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)
  {δ : Equiv.Perm Q.B} (hδM : ∀ i i', Q.M (δ i) (δ i') = Q.M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) {φ : Q.G ≃* Q.G}
  (hφ : ∀ i, φ (Q.cs.simple i) = Q.cs.simple (δ i))

local notation "XX" => P1OF.cpfL Q.cs χ m
local notation "Vx" => FUSS.FussVtx Q.B
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

theorem lT_inv (w : Q.G) (hδM : ∀ i i', Q.M (δ i) (δ i') = Q.M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i)
    (hφ : ∀ i, φ (Q.cs.simple i) = Q.cs.simple (δ i)) :
    (C86.lT Q.cs δ w : Module.End ℝ (Q.B →₀ ℝ)) * C86.lT Q.cs δ.symm (φ.symm w⁻¹) = 1 ∧
      (C86.lT Q.cs δ.symm (φ.symm w⁻¹) : Module.End ℝ (Q.B →₀ ℝ)) * C86.lT Q.cs δ w = 1 := by
  have hl : ∀ (δ : Equiv.Perm Q.B) (w : Q.G) (y : Q.B →₀ ℝ), C86.lT Q.cs δ w y = ρ Q.cs w (Finsupp.mapDomain δ y) := fun _ _ _ => rfl
  have e1 : ∀ y : Q.B →₀ ℝ, Finsupp.mapDomain δ (Finsupp.mapDomain δ.symm y) = y := fun y => by
    rw [← Finsupp.mapDomain_comp, show (⇑δ ∘ ⇑δ.symm) = id from funext δ.apply_symm_apply, Finsupp.mapDomain_id]
  have h1 : (C86.lT Q.cs δ w : Module.End ℝ (Q.B →₀ ℝ)) * C86.lT Q.cs δ.symm (φ.symm w⁻¹) = 1 := by
    refine LinearMap.ext fun y => ?_
    change C86.lT Q.cs δ w (C86.lT Q.cs δ.symm (φ.symm w⁻¹) y) = y
    rw [hl, hl, act_D hδM hδc hφ, φ.apply_symm_apply, e1, F16.Glue.geometricRepresentation_apply_inv_apply]
  exact ⟨h1, mul_eq_one_comm.1 h1⟩

noncomputable local instance instFQ (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

variable (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order)

/-- the place model with `δ` -/
theorem dp {Γ : Type} [Group Γ] [Fintype Γ] (S : RT.TD Q.cs χ Γ) (hS : ∀ w, S.φ.symm w = φ w)
    (hδM : ∀ i i', Q.M (δ i) (δ i') = Q.M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) (hφ : ∀ i, φ (Q.cs.simple i) = Q.cs.simple (δ i)) :
    DP (N3Mixed.pm Q hχ hm hL h2) S (dM δ) (dE Q δ) where
  P := fun x hx => dE_pl Q hχ hδc hx
  t := fun x => rfl
  s := fun x hx => by
    have hk : φ (N3Mixed.kp Q) = N3Mixed.kp Q := phi_prod (χ := Q.chi) hδM (colQ Q hχ hδc) hφ true
    have h1 : N3Mixed.dd Q (dE Q δ x) = Finsupp.mapDomain δ (N3Mixed.dd Q x) := by
      unfold N3Mixed.dd
      rw [dq_D Q hχ hδM hδc hφ, grp_D Q hχ hδM hδc hφ, hk]
    rw [hS]
    change rootRefl Q.cs (N3Mixed.dd Q (dE Q δ x)) = φ (rootRefl Q.cs (N3Mixed.dd Q x))
    have h3 := N3Mixed.dq_root Q (dE Q δ x)
    rw [h1] at h3 ⊢
    exact (RT.phi_rootRefl hδM hδc hφ (N3Mixed.dq_root Q x) h3).symm
  V := fun x hx g => by
    have hk : φ (N3Mixed.kp Q) = N3Mixed.kp Q := phi_prod (χ := Q.chi) hδM (colQ Q hχ hδc) hφ true
    rw [hS]
    change dM δ (FUSSPL.VV Q χ m x (HXRF.grp Q g (N3Mixed.ll Q x))) = FUSSPL.VV Q χ m (dE Q δ x) (HXRF.grp Q (φ g) (N3Mixed.ll Q (dE Q δ x)))
    rw [N3Mixed.ll_grp, N3Mixed.ll_grp, VV_D Q hχ hm hδM hδc hφ hx, map_mul, hk]

include hδM hδc hφ in
theorem TT_it (k : ℕ) (w : Q.G) (n : ℕ) (v : Vx) : (TT χ m (dM δ) k w)^[n] v = TT χ m (dM (δ ^ n)) (k * n) (TWN.wm φ w n) v := by
  induction n with
  | zero =>
    unfold TT rotT
    rw [pow_zero, dM_one]
    change v = fuAct Q.cs 1 v
    unfold fuAct; rw [F16.Glue.geometricRepresentation_one_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold TT rotT
    dsimp only
    rw [fuR_it_D hδM hδc hφ, fuAct_D hδM hδc hφ, dM_mul, fuR_it_act, fuAct_mul, ← Function.iterate_add_apply, ← pow_succ']
    rw [show k + k * n = k * (n + 1) by ring]; rfl

include hχ hm in
theorem vert_VS {v : Vx} (hv : v ∈ verts XX) : (N3Mixed.pm Q hχ hm hL h2).VS v :=
  N3Mixed.PM.face_VS _ ((ROTHOM.mem_verts_iff (cpf_cx Q hχ hm)).1 hv) v (Finset.mem_singleton_self v)

include hχ hm hδM hδc hφ in
theorem TT_vert (k : ℕ) (w : Q.G) {v : Vx} (hv : v ∈ verts XX) : TT χ m (dM δ) k w v ∈ verts XX :=
  ROTLEV.rot_vert Q hχ hm (k, w) (vert_D hδM hδc hφ m hv)

include hχ hm hδM hδc hφ hL h2 in
theorem TT_order (k : ℕ) (w : Q.G) {v : Vx} (hv : v ∈ verts XX) :
    (TT χ m (dM δ) k w)^[(m * χ.order + 2) * (orderOf δ * Nat.card Q.G)] v = v := by
  have hcd : F18.IsColDiag Q δ := ⟨hδM, colQ Q hχ hδc⟩
  set o := orderOf δ * Nat.card Q.G with ho
  have hδo : δ ^ ((m * χ.order + 2) * o) = 1 := by rw [ho, mul_comm, mul_assoc, pow_mul, pow_orderOf_eq_one, one_pow]
  have hw : TWN.wm φ w ((m * χ.order + 2) * o) = 1 := by
    apply F16.Glue.geometricRepresentation_injective Q.cs
    have h1 := TWN.lT_pow hcd hφ w ((m * χ.order + 2) * o)
    rw [hδo, mul_comm (m * χ.order + 2), pow_mul, TWN.lT_order hcd hφ w, one_pow, mul_comm o] at h1
    refine LinearMap.ext fun y => ?_
    have h3 := congrArg (fun T : Module.End ℝ (Q.B →₀ ℝ) => T y) h1
    change ρ Q.cs _ (Finsupp.mapDomain id y) = y at h3
    rw [Finsupp.mapDomain_id] at h3
    rw [h3, F16.Glue.geometricRepresentation_one_apply]
  rw [TT_it Q hδM hδc hφ, hδo, hw]
  unfold TT
  rw [dM_one]
  have h4 := N3Mixed.PM.T_period (N3Mixed.pm Q hχ hm hL h2) 0 (k * o) (1 : Q.G) (vert_VS Q hχ hm hL h2 hv)
  rw [show k * ((m * χ.order + 2) * o) = 0 + k * o * (m * χ.order + 2) by ring, h4]
  exact ROTLEV.rot_one Q v

include hχ hm hδM hδc hL h2 in
open Classical in
/-- **the signed count of the kept faces, every exponent** -/
theorem countQ (k : ℕ) (w : Q.G) :
    ∑ f ∈ (P1OF.cpfL Q.cs χ m).filter (fun f => f.image (TT χ m (dM δ) k w) = f), (-1 : ℚ) ^ N3Mixed.orbN (TT χ m (dM δ) k w) f =
      (-((m * χ.order : ℕ) : ℚ) - 1) ^ C86.eigT (C86.lT Q.cs δ w) (Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2))) := by
  obtain ⟨φ, hφ⟩ := RT.exists_phi Q.cs hδM
  have hcd : F18.IsColDiag Q δ := ⟨hδM, colQ Q hχ hδc⟩
  set L := m * χ.order + 2 with hL'
  have hL0 : 0 < L := by omega
  set o := orderOf δ * Nat.card Q.G with ho
  have ho0 : 0 < o := Nat.mul_pos (orderOf_pos δ) Nat.card_pos
  obtain ⟨u, l, r, A, hu, Sc⟩ := N3Mixed.exists_multM χ.order m k (L * o) (by omega) (Nat.mul_pos hL0 ho0) (Dvd.intro _ rfl)
  have hN1 : 1 < L * o := by have := Nat.le_mul_of_pos_right L ho0; omega
  obtain ⟨n, -, hn⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hN1
  set p := N3Mixed.pm Q hχ hm hL h2 with hp
  have hcdu := TWN.colDiag_pow hcd u
  have hδcu : ∀ i, χ.colour ((δ ^ u) i) = χ.colour i := fun i => by
    have h := hcdu.2 i
    rw [hχ] at h
    exact Bool.not_inj h
  obtain ⟨ψ, hψ⟩ := RT.exists_phi Q.cs hcdu.1
  set T := TT χ m (dM δ) k w with hT
  set k' := u * k + (m * χ.order + 2) with hk'
  set T' := TT χ m (dM (δ ^ u)) k' (TWN.wm φ w u) with hT'
  have h1 : ∀ v ∈ verts XX, T' v = T^[u] v := by
    intro v hv
    rw [hT, TT_it Q hδM hδc hφ, hT', hk', mul_comm u k]
    have h := N3Mixed.PM.T_period p (k * u) 1 (TWN.wm φ w u) (vert_VS Q hχ hm hL h2 (vert_D hcdu.1 hδcu hψ m hv))
    rw [one_mul] at h
    exact h
  have hTv : ∀ (j : ℕ), ∀ v ∈ verts XX, T^[j] v ∈ verts XX := by
    intro j v hv
    induction j with
    | zero => exact hv
    | succ j ih => rw [Function.iterate_succ_apply']; exact TT_vert Q hχ hm hδM hδc hφ k w ih
  have hTN : ∀ (q : ℕ), ∀ v ∈ verts XX, T^[L * o * q] v = v := by
    intro q v hv
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, TT_order Q hχ hm hδM hδc hφ hL h2 k w hv, ih]
  have h3 : ∀ v ∈ verts XX, T v = T'^[n] v := by
    intro v hv
    have h5 : ∀ j : ℕ, T'^[j] v = T^[u * j] v := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, h1 _ (hTv _ v hv), ← Function.iterate_add_apply, Nat.mul_succ, add_comm]
    have h4 : u * n = 1 + L * o * (u * n / (L * o)) := by rw [← hn, add_comm]; exact (Nat.div_add_mod _ _).symm
    rw [h5, h4, Function.iterate_add_apply, hTN _ v hv]; rfl
  have hfv : ∀ f ∈ XX, ∀ v ∈ f, v ∈ verts XX := fun f hf v hv => face_vert Q hχ hm hf hv
  have e : ∑ f ∈ (P1OF.cpfL Q.cs χ m).filter (fun f => f.image T = f), (-1 : ℚ) ^ N3Mixed.orbN T f = ∑ f ∈ (P1OF.cpfL Q.cs χ m).filter (fun f => f.image T' = f), (-1 : ℚ) ^ N3Mixed.orbN T' f := by
    refine Finset.sum_congr ?_ ?_
    · refine Finset.filter_congr fun f hf => fix_congr' (fun v hv => h1 v (hfv f hf v hv)) fun v hv => h3 v (hfv f hf v hv)
    · intro f hf
      obtain ⟨hf, hf'⟩ := Finset.mem_filter.1 hf
      have hf2 := (fix_congr' (fun v hv => h1 v (hfv f hf v hv)) fun v hv => h3 v (hfv f hf v hv)).2 hf'
      rw [orb_pow' (fun v hv => h1 v (hfv f hf v hv)) (fun v hv => h3 v (hfv f hf v hv)) hf2]
  -- the inverse of `δ^u`
  have hM' : ∀ i i', Q.M ((δ ^ u).symm i) ((δ ^ u).symm i') = Q.M i i' := fun i i' => by
    rw [← hcdu.1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hc' : ∀ i, χ.colour ((δ ^ u).symm i) = χ.colour i := fun i => by rw [← hδcu, Equiv.apply_symm_apply]
  have hψ' : ∀ i, ψ.symm (Q.cs.simple i) = Q.cs.simple ((δ ^ u).symm i) := fun i => by
    rw [MulEquiv.symm_apply_eq, hψ, Equiv.apply_symm_apply]
  let S := RT.holTD hL hM' hc' hψ'
  let a := (S.ι (RT.cox χ ^ l) * S.d)⁻¹
  let τ := (a ^ r)⁻¹ * S.ι (RT.cox χ)
  have ha : S.IsA l a := ⟨inv_inv _⟩
  have hτ : a ^ r = S.ι (RT.cox χ) * τ⁻¹ := by simp only [τ]; group
  have H : DP p S (dM (δ ^ u)) (dE Q (δ ^ u)) := dp Q hχ hm hL h2 S (fun w => rfl) hcdu.1 hδcu hψ
  have hs := sum_sectorsD H hL h2 Sc ha hτ (TWN.wm φ w u)
  have hs2 := S.sector_sumG hL h2 (e := fun w μ => C86.eigT (C86.lT Q.cs (δ ^ u).symm w) μ)
    (fun m _ v w => C86.ncT Q.irr χ hM' hc' hψ' m v w) (S.φ (TWN.wm φ w u)⁻¹) ha Sc.hr hτ Sc.modA Sc.modl
  set μ := Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2)) with hμ
  have hLc : ((m : ℂ) * χ.order + 2) ≠ 0 := by exact_mod_cast hL0.ne'
  have hμL : μ ^ L = 1 := by
    rw [hμ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by rw [hL']; push_cast; field_simp⟩
  have he : Complex.exp (2 * Real.pi * Complex.I * (l * r + 1 : ℕ) / (r * χ.order)) = μ ^ u := by
    have h5 : (r : ℂ) ≠ 0 := by exact_mod_cast Sc.hr.ne'
    have h6 : (χ.order : ℂ) ≠ 0 := by exact_mod_cast (show χ.order ≠ 0 by omega)
    have h7 : ((m : ℂ) * χ.order + 2) * (l * r + 1) = r * χ.order * (u * k + (m * χ.order + 2)) := by
      have h8 : (m * χ.order + 2) * (l * r + 1) = r * χ.order * (u * k + (m * χ.order + 2)) := by
        have h9 := Sc.hk
        calc (m * χ.order + 2) * (l * r + 1) = r * (l * (m * χ.order + 2)) + (m * χ.order + 2) := by ring
          _ = r * (l * (m * χ.order + 2) + A) := by rw [← Sc.hrA]; ring
          _ = _ := by rw [← h9]; ring
      exact_mod_cast h8
    rw [hμ, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    have h10 : ((l * r + 1 : ℕ) : ℂ) / (r * χ.order) = (u * k) / (m * χ.order + 2) + 1 := by
      rw [div_add_one hLc, div_eq_div_iff (mul_ne_zero h5 h6) hLc]; push_cast; linear_combination h7
    calc _ = 2 * Real.pi * Complex.I * (((l * r + 1 : ℕ) : ℂ) / (r * χ.order)) := by ring
      _ = _ := by rw [h10]; push_cast; ring
  have hμ0 : μ ≠ 0 := Complex.exp_ne_zero _
  have hconj : (μ ^ u)⁻¹ = starRingEnd ℂ (μ ^ u) := by
    apply Complex.inv_eq_conj
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hμL hL0.ne', one_pow]
  have h11 : C86.eigT (C86.lT Q.cs (δ ^ u).symm (ψ.symm (TWN.wm φ w u)⁻¹)) (μ ^ u) = C86.eigT (C86.lT Q.cs δ w) μ := by
    obtain ⟨i1, i2⟩ := lT_inv Q (TWN.wm φ w u) hcdu.1 hδcu hψ
    rw [eigT_inv i1 i2 (pow_ne_zero u hμ0), hconj, TWN.eigT_conj, TWN.lT_pow hcd hφ]
    exact TWN.eigT_pow _ (Nat.mul_pos hL0 ho0) (by rw [mul_comm, pow_mul, TWN.lT_order hcd hφ w, one_pow]) (by rw [pow_mul, hμL, one_pow]) hu
  rw [e]
  refine Eq.trans ?_ ((hs.trans hs2).trans ?_)
  · congr!
  · rw [he]
    refine (congrArg _ h11).trans ?_
    congr 1
    have : (r : ℚ) * A = m * χ.order + 2 := by exact_mod_cast Sc.hrA
    rw [this]; push_cast; ring

include hχ hδM hδc in
/-- **the reduced Euler number of the orbit complex** -/
theorem rchiQ (hm : 1 ≤ m) (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (k : ℕ) (w : Q.G) :
    LCTRE.rchi (orbitS XX {fun v => rotT χ m (k, w) (dM δ v)}) =
      -(-((m * χ.order : ℕ) : ℤ) - 1) ^ C86.eigT (C86.lT Q.cs δ w) (Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2))) := by
  have h := countQ Q hχ hm hδM hδc hL h2 k w
  have hTT : (fun v => rotT χ m (k, w) (dM δ v)) = TT χ m (dM δ) k w := rfl
  rw [hTT]
  rw [ROTLEV.rchi_orbN (cpf_cx Q hχ hm)]
  congr 1
  have h' : ((∑ t ∈ (P1OF.cpfL Q.cs χ m).filter (fun t => t.image (TT χ m (dM δ) k w) = t), (-1 : ℤ) ^ N3Mixed.orbN (TT χ m (dM δ) k w) t : ℤ) : ℚ) =
      (((-((m * χ.order : ℕ) : ℤ) - 1) ^ C86.eigT (C86.lT Q.cs δ w) (Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2))) : ℤ) : ℚ) := by
    push_cast
    rw [Nat.cast_mul] at h
    refine Eq.trans ?_ h
    congr!
  exact_mod_cast h'

end Q
end TWLEV

/-! ## Part 6: one map over a flat -/

set_option maxHeartbeats 800000

/-! ### one twisted map over a flat -/

namespace TWLEV
open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY

section Choice
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σr" => F16.CoxeterSystem.geometricRepresentation
local notation "bf" => F16.CoxeterMatrix.geometricForm M
local notation "V2" => ((B →₀ ℝ) × (B →₀ ℝ))

theorem form_D {δ : Equiv.Perm B} (hδM : ∀ i i', M (δ i) (δ i') = M i i') (u v : B →₀ ℝ) :
    bf (Finsupp.mapDomain δ u) (Finsupp.mapDomain δ v) = bf u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hf, hg, map_add, LinearMap.add_apply]
  | single j a =>
    have hs : Finsupp.single (δ j) a = a • (simpleRoot (δ j) : B →₀ ℝ) := by
      unfold F16.simpleRoot
      rw [Finsupp.smul_single_one]
    have hs' : Finsupp.single j a = a • (simpleRoot j : B →₀ ℝ) := by
      unfold F16.simpleRoot
      rw [Finsupp.smul_single_one]
    rw [Finsupp.mapDomain_single, hs, hs', LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_left,
      F49.BaseApi.form_mapDomain δ (fun k l => (hδM k l).symm) j v]

/-- a linear map on both factors of `V ⊗ ℂ = V × V` -/
noncomputable def gL (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) : V2 →ₗ[ℝ] V2 := LinearMap.prodMap g g

theorem gL_app (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (z : V2) : gL g z = (g z.1, g z.2) := rfl

theorem gL_rotL (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (θ : ℝ) (z : V2) : gL g (rotL B θ z) = rotL B θ (gL g z) := by
  simp only [gL_app, rotL_apply, map_sub, map_add, map_smul]

/-- if `g z = exp(iθ) z` and `z` is not orthogonal to `β`, then each solution `v` of
`g t_β v = exp(iθ) v` is orthogonal to `β` -/
theorem drop_one (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hinv : ∀ x y, bf (g x) (g y) = bf x y) (θ : ℝ) (β : B →₀ ℝ) (t : (B →₀ ℝ) → (B →₀ ℝ))
    (ht : ∀ v, t v = v - (2 * bf β v) • β) (z : V2) (hz : gL g z = rotL B θ z) (hm : ¬ (bf β z.1 = 0 ∧ bf β z.2 = 0))
    (v : V2) (hv : gL g (t v.1, t v.2) = rotL B θ v) : bf β v.1 = 0 ∧ bf β v.2 = 0 := by
  set a := bf β v.1 with ha
  set b := bf β v.2 with hb
  have hrot : ∀ x y : V2, bf (rotL B θ x).1 (rotL B θ y).1 + bf (rotL B θ x).2 (rotL B θ y).2 = bf x.1 y.1 + bf x.2 y.2 := by
    intro x y
    simp only [rotL_apply, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination (bf x.1 y.1 + bf x.2 y.2) * Real.sin_sq_add_cos_sq θ
  have key : ∀ y : V2, gL g y = rotL B θ y → a * bf β y.1 + b * bf β y.2 = 0 := by
    intro y hy
    have h1 := hrot v y
    rw [← hv, ← hy] at h1
    simp only [gL_app, hinv] at h1
    rw [ht, ht] at h1
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ← ha, ← hb] at h1
    linarith
  have hJ : gL g (rotL B (Real.pi / 2) z) = rotL B θ (rotL B (Real.pi / 2) z) := by
    rw [rotL_comm, ← hz]; exact gL_rotL g _ _
  have k1 := key z hz
  have k2 := key _ hJ
  rw [rotL_apply] at k2
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_sub, add_zero, map_neg] at k2
  set c := bf β z.1 with hc
  set d := bf β z.2 with hd
  have hcd : 0 < c ^ 2 + d ^ 2 := by
    rcases not_and_or.1 hm with h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg d]
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg c]
  have e1 : a * (c ^ 2 + d ^ 2) = 0 := by linear_combination c * k1 - d * k2
  have e2 : b * (c ^ 2 + d ^ 2) = 0 := by linear_combination d * k1 + c * k2
  exact ⟨(mul_eq_zero.1 e1).resolve_right hcd.ne', (mul_eq_zero.1 e2).resolve_right hcd.ne'⟩

/-- the solutions for `g p` -/
noncomputable def SolG (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (θ : ℝ) (p : W) : Submodule ℝ V2 := LinearMap.ker (gL (g ∘ₗ (σr cs p : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) - rotL B θ)

theorem mem_SolG (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (θ : ℝ) (p : W) (z : V2) :
    z ∈ SolG cs g θ p ↔ gL (g ∘ₗ (σr cs p : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) z = rotL B θ z := by
  unfold SolG; rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

/-- for an isometry `g`, some `p` in the pointwise stabilizer of the flat has all the solutions for `g p` over the flat -/
theorem exists_pG (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hinv : ∀ x y, bf (g x) (g y) = bf x y) (E : Set W) (θ : ℝ) :
    ∃ p ∈ N3Mixed.PS cs E, ∀ z : V2, gL (g ∘ₗ (σr cs p : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) z = rotL B θ z → z.1 ∈ N3Mixed.flatOf cs E ∧ z.2 ∈ N3Mixed.flatOf cs E := by
  classical
  obtain ⟨X, hX⟩ : (N3Mixed.flatOf cs E).FG := IsNoetherian.noetherian _
  have hXY : ∀ v : W, (∀ x ∈ X, σr cs v x = x) ↔ v ∈ N3Mixed.PS cs E := by
    intro v
    constructor
    · intro h y hy
      have hsub : Submodule.span ℝ (X : Set (B →₀ ℝ)) ≤ LinearMap.eqLocus (σr cs v) LinearMap.id :=
        Submodule.span_le.2 (fun x hx => LinearMap.mem_eqLocus.2 (h x hx))
      exact LinearMap.mem_eqLocus.1 (hsub (hX ▸ hy))
    · intro h x hx
      exact h x (hX ▸ Submodule.subset_span hx)
  obtain ⟨z0, J, hJ⟩ := F53.StabApi.fix_parabolic cs X
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image (N3Mixed.PS cs E) (fun x => Module.finrank ℝ (SolG cs g θ x)) (Set.toFinite _)
    ⟨1, fun y _ => F16.Glue.geometricRepresentation_one_apply cs y⟩
  refine ⟨p, hp, ?_⟩
  intro z hz
  rw [N3Mixed.mem_flat, N3Mixed.mem_flat, ← forall₂_and]
  intro q hq
  by_contra hcon
  let S : Subgroup W :=
    { carrier := {v | σr cs v z.1 = z.1 ∧ σr cs v z.2 = z.2}
      mul_mem' := by
        rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        exact ⟨by rw [F16.Glue.geometricRepresentation_mul_apply, hb1, ha1], by rw [F16.Glue.geometricRepresentation_mul_apply, hb2, ha2]⟩
      one_mem' := ⟨F16.Glue.geometricRepresentation_one_apply cs _, F16.Glue.geometricRepresentation_one_apply cs _⟩
      inv_mem' := by
        rintro a ⟨ha1, ha2⟩
        constructor
        · have := F16.Glue.geometricRepresentation_inv_apply_apply cs a z.1
          rwa [ha1] at this
        · have := F16.Glue.geometricRepresentation_inv_apply_apply cs a z.2
          rwa [ha2] at this }
  have hgPS : q ∈ N3Mixed.PS cs E := fun y hy => (N3Mixed.mem_flat cs E y).1 hy q hq
  have hgP : q ∈ (F16.parabolic cs (J : Set B)).map (MulAut.conj z0).toMonoidHom := (hJ q).1 ((hXY q).2 hgPS)
  have hnot : ¬ ∀ j ∈ (J : Set B), cs.simple j ∈ S.comap (MulAut.conj z0).toMonoidHom := by
    intro hall
    have h1 := (F16.Glue.parabolic_le_iff cs (J := (J : Set B)) (H := S.comap (MulAut.conj z0).toMonoidHom)).2 hall
    obtain ⟨v, hv, hvg⟩ := Subgroup.mem_map.1 hgP
    have h2 := h1 hv
    rw [Subgroup.mem_comap, hvg] at h2
    exact hcon h2
  push Not at hnot
  obtain ⟨j, hj, hjS⟩ := hnot
  have htS : z0 * cs.simple j * z0⁻¹ ∉ S := fun h => hjS (by rw [Subgroup.mem_comap]; exact h)
  have htP : z0 * cs.simple j * z0⁻¹ ∈ N3Mixed.PS cs E := (hXY _).1 ((hJ _).2 (Subgroup.mem_map.2 ⟨cs.simple j, F16.Glue.simple_mem_parabolic cs hj, rfl⟩))
  set t := z0 * cs.simple j * z0⁻¹ with htdef
  have htv := F16.Glue.geometricRepresentation_conj_apply cs z0 j
  rw [← htdef] at htv
  set β := σr cs z0 (F16.simpleRoot j) with hβ
  have hmz : ¬ (bf β z.1 = 0 ∧ bf β z.2 = 0) := by
    rintro ⟨h1, h2⟩
    exact htS ⟨by rw [htv, h1]; simp, by rw [htv, h2]; simp⟩
  have hip : ∀ x y, bf ((g ∘ₗ (σr cs p : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) x) ((g ∘ₗ (σr cs p : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) y) = bf x y := fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hinv]
    exact F16.Glue.geometricForm_geometricRepresentation cs p x y
  have hpt : ∀ v : V2, gL (g ∘ₗ (σr cs (p * t) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) v = gL (g ∘ₗ (σr cs p : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) (σr cs t v.1, σr cs t v.2) := fun v =>
    Prod.ext (congrArg g (F16.Glue.geometricRepresentation_mul_apply cs p t v.1)) (congrArg g (F16.Glue.geometricRepresentation_mul_apply cs p t v.2))
  have hstep : ∀ v ∈ SolG cs g θ (p * t), bf β v.1 = 0 ∧ bf β v.2 = 0 := by
    intro v hv
    rw [mem_SolG, hpt] at hv
    exact drop_one _ hip θ β (fun v => σr cs t v) htv z hz hmz v hv
  have hlt : SolG cs g θ (p * t) < SolG cs g θ p := by
    refine lt_of_le_of_ne ?_ ?_
    · intro v hv
      obtain ⟨h1, h2⟩ := hstep v hv
      rw [mem_SolG, hpt, htv, htv, h1, h2] at hv
      rw [mem_SolG]
      simpa using hv
    · intro he
      exact hmz (hstep z (he ▸ (mem_SolG cs _ _ _ _).2 hz))
  exact absurd (hmin (p * t) fun y hy => by rw [F16.Glue.geometricRepresentation_mul_apply, htP y hy, hp y hy])
    (not_le.2 (Submodule.finrank_lt_finrank_of_lt hlt))

end Choice
end TWLEV

namespace TWLEV
open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED
open FUSSPL hiding IsPl

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section FlatOne
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

local notation "XX" => P1OF.cpfL Q.cs χ m
local notation "Vx" => FUSS.FussVtx Q.B
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

include hχ hm in
/-- **from a flat to the whole space**: the orbit complex of one twisted map over a flat is the orbit complex of one twisted map on the whole complex -/
theorem flat_one (D : Set Q.G) (k : ℕ) (w : Q.G) {δ : Equiv.Perm Q.B} (hδ : Keeps χ δ) :
    ∃ u : Q.G, orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) {twP χ m (k, w, δ)} = orbitS XX {twP χ m (k, u, δ)} := by
  obtain ⟨φ, hφ⟩ := (letI : Fintype Q.G := Fintype.ofFinite Q.G; RT.exists_phi Q.cs hδ.1)
  let g : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) := (ρ Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) ∘ₗ (Finsupp.lmapDomain ℝ ℝ δ : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))
  have hinv : ∀ x y, F16.CoxeterMatrix.geometricForm Q.M (g x) (g y) = F16.CoxeterMatrix.geometricForm Q.M x y := fun x y =>
    (F16.Glue.geometricForm_geometricRepresentation Q.cs w _ _).trans (form_D hδ.1 x y)
  obtain ⟨p, hp, hsol⟩ := exists_pG Q.cs g hinv D (ang Q χ m k)
  have hp' : ∀ y ∈ fixSet Q.cs D, ρ Q.cs p y = y := hp
  refine ⟨w * φ p, ?_⟩
  have hu : ∀ v : Vx, twP χ m (k, w * φ p, δ) v = twP χ m (k, w, δ) (R3EVEN.fuAct Q.cs p v) := fun v => by
    unfold twP rotT
    dsimp only
    rw [fuAct_D hδ.1 hδ.2 hφ, fuAct_mul]
  have hT : ∀ v : Vx, v.pt ∈ fixSet Q.cs D → twP χ m (k, w * φ p, δ) v = twP χ m (k, w, δ) v := fun v hv => by
    rw [hu]
    congr 1
    obtain ⟨a, c, y⟩ := v
    exact congrArg (FUSS.FussVtx.mk a c) (hp' y hv)
  rw [FUSSRED.orbitS_part (FUSSRED.mem_on Q hχ hm D)]
  refine ROTHOM.orbitS_congr fun s hs => ?_
  rw [inv_union, inv_iff_pts Q hχ hm D hs, inv_singleton, inv_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Finset.image_congr fun v hv => hT v (h1 v hv)]; exact h2
  · intro h
    have hpts : ∀ v ∈ s, v.pt ∈ fixSet Q.cs D := by
      set x := ∑ v ∈ s, ray χ m false v with hx
      have hfix : LL Q χ m δ (k, w * φ p) x = x := by
        rw [hx, map_sum]
        have h1 := Finset.sum_image (f := fun v => ray χ m false v) (OrbitApi.injOn_of_image_eq h)
        rw [h] at h1
        rw [h1]
        exact Finset.sum_congr rfl fun v hv => (ray_T Q hχ hm hδ.1 hδ.2 hφ false (k, w * φ p) (face_vert Q hχ hm hs hv)).symm
      rw [LL_fix] at hfix
      have hg : gL (g ∘ₗ (ρ Q.cs p : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))) x = rotL Q.B (ang Q χ m k) x := by
        rw [← hfix]
        have e : ∀ y : Q.B →₀ ℝ, ρ Q.cs w (Finsupp.mapDomain δ (ρ Q.cs p y)) = ρ Q.cs (w * φ p) (Finsupp.mapDomain δ y) := fun y => by
          rw [act_D hδ.1 hδ.2 hφ, F16.Glue.geometricRepresentation_mul_apply]
        exact Prod.ext (e x.1) (e x.2)
      obtain ⟨hx1, hx2⟩ := hsol x hg
      rw [← inv_iff_pts Q hχ hm D hs]
      rintro _ ⟨q, hq, rfl⟩
      have hqx : wL Q.cs q x = x := Prod.ext ((N3Mixed.mem_flat Q.cs D _).1 hx1 q hq) ((N3Mixed.mem_flat Q.cs D _).1 hx2 q hq)
      have hqf : s.image (R3EVEN.fuAct Q.cs q) ∈ XX := FCHSIXW.rot_face Q hχ hm (0, q) hs
      have hqinj : Set.InjOn (R3EVEN.fuAct Q.cs q) (s : Set Vx) := fun v _ v' _ h => by
        obtain ⟨a, c, y⟩ := v
        obtain ⟨a', c', y'⟩ := v'
        obtain ⟨h1, h3, h4⟩ := FUSS.FussVtx.mk.inj h
        have h5 := congrArg (ρ Q.cs q⁻¹) h4
        dsimp only at h5 h1 h3
        rw [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at h5
        rw [h1, h3, h5]
      have hsum : ∑ v ∈ s.image (R3EVEN.fuAct Q.cs q), ray χ m false v = ∑ v ∈ s, ray χ m false v := by
        rw [Finset.sum_image hqinj, ← hx, ← hqx, hx, map_sum]
        exact Finset.sum_congr rfl fun v _ => ray_W Q hχ q false v
      exact Finset.Subset.antisymm (N3Mixed.fanP Q.cs Q.irr χ m hm _ hqf s hs hsum) (N3Mixed.fanP Q.cs Q.irr χ m hm s hs _ hqf hsum.symm)
    exact ⟨hpts, by rw [← Finset.image_congr fun v hv => hT v (hpts v hv)]; exact h⟩

end FlatOne
end TWLEV

set_option maxHeartbeats 400000

/-! ## Part 7: the proofs of the statements -/

namespace TWLEV
open F1 F16 F18 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Fin
open scoped TensorProduct

theorem onemap_proof : TWONEMAP := by
  intro B W _ _ M _ _ cs hI χ m hm δ hδ k w
  have hm1 : 1 ≤ m := by omega
  let Q : CoxFactor := CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  have hL := F44.OptApi.levelsL1_at cs hI χ
  have h2 : 2 ≤ χ.order := F59.Orb.order_ge_two (CoxFactor.mk B M W cs χ hI)
  obtain ⟨h1, h3, h4⟩ := cm_setD Q (χ := χ) rfl hm ∅ {(k, w, δ)} (by rintro _ rfl; exact hδ)
  rw [ROTLEV.on_none, Set.image_singleton] at h1 h3 h4
  have e : EP cs χ m ∅ {(k, w, δ)} = EigP cs χ m (k, w, δ) := by unfold EP; simp
  have h5 : dim (orbitS (cpfL cs χ m) {twP χ m (k, w, δ)}) = (Module.finrank ℂ (EigP cs χ m (k, w, δ)) : ℤ) - 1 := by rw [← e]; exact h4
  exact ROTLEV.hom_of h1 h3 h5 (rchiQ Q (χ := χ) rfl hδ.1 hδ.2 hm1 hL h2 k w)

theorem whole_proof : TWWHOLE := by
  intro B W _ _ M _ _ cs hI χ m hm δ hδ k w
  have hm1 : 1 ≤ m := by omega
  let Q : CoxFactor := CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  obtain ⟨φ, hφ⟩ := (letI : Fintype W := Fintype.ofFinite W; RT.exists_phi cs hδ.1)
  have hY : IsComplex (cpfL cs χ m) := cpf_cx Q (χ := χ) rfl hm1
  obtain ⟨h1, h2⟩ : SHL.Shellable (cpfL cs χ m) ∧ (Fintype.card B : ℤ) = dim (cpfL cs χ m) + 1 := FCHSIXW.shell Q (χ := χ) rfl hm1
  have hCM : IsCM (cpfL cs χ m) := SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ h1
  have hd : dim (cpfL cs χ m) = (Fintype.card B : ℤ) - 1 := by omega
  have hr := (onemap_proof B W M cs hI χ m hm δ hδ k w).2.1
  have hface : ∀ s ∈ cpfL cs χ m, s.image (twP χ m (k, w, δ)) ∈ cpfL cs χ m := fun s hs => by
    have h := FCHSIXW.rot_face Q (χ := χ) rfl hm1 (k, w) (face_D hδ.1 hδ.2 hφ m hs)
    rw [Finset.image_image] at h
    exact h
  have hinj : Set.InjOn (twP χ m (k, w, δ)) (verts (cpfL cs χ m) : Set (FussVtx B)) := fun v hv v' hv' h =>
    dM_inj (ROTLEV.rot_injOn Q (χ := χ) rfl hm1 (k, w) (Finset.mem_coe.2 (vert_D hδ.1 hδ.2 hφ m (Finset.mem_coe.1 hv)))
      (Finset.mem_coe.2 (vert_D hδ.1 hδ.2 hφ m (Finset.mem_coe.1 hv'))) h)
  obtain ⟨γ, hγ⟩ := ROTLEV.whole_perm hY hinj hface
  exact ⟨hface, (ROTLEV.whole_trace hY hCM hface hd hr γ hγ).1, ⟨γ, hγ⟩, fun γ' hγ' => (ROTLEV.whole_trace hY hCM hface hd hr γ' hγ').2⟩

theorem sets_proof : TWSETS := fun B W _ _ M _ _ cs hI χ m hm D H hH =>
  cm_setD (CoxFactor.mk B M W cs (P1MKB.swapC χ) hI) (χ := χ) rfl hm D H hH

theorem flat_proof : TWFLAT := by
  intro B W _ _ M _ _ cs hI χ m hm δ hδ k w D
  let Q : CoxFactor := CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  obtain ⟨u, hu⟩ := flat_one Q (χ := χ) rfl (by omega : 1 ≤ m) D k w hδ
  have h := onemap_proof B W M cs hI χ m hm δ hδ k u
  have hd := (sets_proof B W M cs hI χ m hm D {(k, w, δ)} (by rintro _ rfl; exact hδ)).2.2
  rw [Set.image_singleton] at hd
  have hu' : orbitS (cpfmOn cs χ m (fixSet cs D)) {twP χ m (k, w, δ)} = orbitS (cpfL cs χ m) {twP χ m (k, u, δ)} := hu
  have hs : Module.finrank ℂ (EP cs χ m D {(k, w, δ)}) = Module.finrank ℂ (EigP cs χ m (k, u, δ)) := by
    have h1 := h.1.2.2
    rw [hu'] at hd
    omega
  rw [hu', hs]
  exact h

/-- no hypothesis is left -/
theorem unitProof_TWLEV : UNIT_TWLEV := ⟨onemap_proof, whole_proof, flat_proof, sets_proof⟩

/-- fidelity: -/
theorem fid_one {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m k : ℕ) (w : W) :
    twP χ m (k, w, 1) = rotT χ m (k, w) ∧ EigP cs χ m (k, w, 1) = ROTLEV.EigC cs χ m (k, w) := by
  constructor
  · funext v; unfold twP; dsimp only; rw [dM_id]
  · unfold EigP ROTLEV.EigC; dsimp only; rw [lmap_one, LinearMap.comp_id]

/-- fidelity: `T` on a vertex `(a^c, p)`, for `k = 0`: `(a^c, p) ↦ ((δ a)^c, w δ p)` -/
theorem fid_zero {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (w : W) (δ : Equiv.Perm B)
    (a p : B →₀ ℝ) (c : ℕ) : twP χ m (0, w, δ) ⟨a, c, p⟩ =
      ⟨Finsupp.mapDomain δ a, c, F16.CoxeterSystem.geometricRepresentation cs w (Finsupp.mapDomain δ p)⟩ := rfl

end Fin

end TWLEV
