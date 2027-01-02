# Correspondence between the two papers and the Lean statements

- The fan paper: *Cluster parking functions and the doubled cluster fan*.
- The geometry paper: *Convex polytopes and cluster stability spaces from doubled cluster fans*.

This list has the 196 numbered statements of the two papers, in the order of the papers and with their present numbers. A statement that both papers print has two entries. Each entry has the printed text (in the TeX form of the paper, with its macros, and with numbers in the place of references), the status, the Lean theorems with the file that has the proof, and a note on the range. `PAPERS.tsv` is the same list as a table. The list and the table have two more entries, which have no number: the facts (C1), (C2) and (C3), before Proposition 5.1 of the geometry paper, and the comparison of the complexes in Section 10.1 of the fan paper, before its Theorem 11.1. The last column of `PAPERS.tsv` compares the printed text with the earlier version of the text, which is not in this repository. The exact Lean statements are in `ClusterFan/Challenge.lean` (the eight main theorems), `VERIFY.md`, `VERIFY-FAN.md` and `VERIFY-GEOMETRY.md`, and `WhatTheStatementsMean.md` has the main ones in words.

**Status words.** *Formal proof*: the Lean theorems of the entry together cover the printed statement. They compile without `sorry` and use the axioms `propext`, `Classical.choice` and `Quot.sound` only. A theorem can say more than the printed statement. If the note names a clause, the clause is the part that belongs to the statement. If the note says that a part has no Lean theorem or no Lean statement, the theorems cover the other parts.

| Status | Fan paper | Geometry paper |
|---|---|---|
| formal proof | 110 | 71 |
| formal proof with one cited hypothesis | 0 | 0 |
| definition, nothing to prove | 8 | 4 |
| question of the paper, no claim | 2 | 1 |
| no formal proof | 0 | 0 |

**Statements without a formal proof:** none.

**Lean names.** A name such as `ClusterFan.Theorem_7_1_a` has the number of an earlier version of the text, which was one paper. The entries have the present numbers. The theorems that were new in `cluster-fan-v1.5` have the present numbers or a name in words. Each theorem of the list has also an alias with the present number: `FanPaper.Theorem_8_6` or `GeometryPaper.Lemma_B_4`, and `_part1`, `_part2` and so on if `PAPERS.tsv` lists more than one theorem, in the order of that table. The aliases are in `PresentNumbers.lean` and at the end of `Separate.lean`.

**Reader's comparison.** An AI reader compared the 16 Lean theorems of the rows `N1` to `N16` of `CLAIMS.tsv` with the printed text; it wrote down what Lean says before it saw the paper. SAME: the Lean theorem says the same as the printed clauses that it covers. STRONGER: it says more. The verdict is only for the range that the entry gives to this theorem. There was no verdict WEAKER and no verdict DIFFERENT. For the rows `N17` to `N29` AI readers compared the Lean statement with a written claim and not with the printed text; Section 6 of `VERIFY.md` has the result. For the rows `N30` to `N43`, which were new in `cluster-fan-v1.2`, an AI reader that had not written them compared the statements with the printed sentences; it saw no proof in Lean. FAITHFUL: the Lean statement says what the sentence says. FAITHFUL ON ITS SCOPE: it says this only for the range that the entry names. The two theorems `Negative_simple_link_data` and `No_symmetric_polytope_data` are not printed statements and have no verdict of their own. An entry without a comparison line has no theorem with such a reading against the printed text. The author compared the formal statements of the main theorems with the printed ones. No person has compared the other formal statements. For the rows `N44` to `N54`, which were new in `cluster-fan-v1.3`, an AI reader that had not written them wrote down what Lean says before it saw the paper, from a file without comments and proofs, and then compared the two. Six are FAITHFUL and two are STRONGER. Three are WEAKER, which means that this one theorem says less than the printed statement: `Uniform_first_level`, `Uniform_polytopes` and `Uniform_sufficiency`. The entry says what is missing and which other theorem has it. The eight main theorems of the two papers have one statement each in `ClusterFan/Challenge.lean`, which was new in `cluster-fan-v1.4`. Two AI readers of two model families compared these eight statements with the printed theorems, without the names and without the proofs, and found a match for each. `READERS.md` has their reports. For the 17 theorems of the rows `N60` to `N72`, which were new in `cluster-fan-v1.5`, one AI reader that had not written them wrote down what Lean says before it opened the printed text of that part of the items, and then compared the two. EQUAL: the statement says the claim. STRONGER: it says more. The reader saw the part of the printed text that each item claims, and the verdict is only for this part. It gave no other verdict to these theorems. Section 6 of `VERIFY.md` has the limits of this reading.

# The fan paper: *Cluster parking functions and the doubled cluster fan*

<a id="fan-main-theorem"></a>
## Main Theorem of the fan paper

Printed text:

> Let $W$ be a finite irreducible reflection group with Coxeter number $h$, let $F$ be an element of the dihedral group generated by $R$ and $S$, and let $w\in W$. The faces $\tau$ of $\CPF(W)$ with $(F\circ w)(\tau)=\tau$, ordered by inclusion, form the face poset of a simplicial complex $K(F,w)$. This complex is pure and homotopy Cohen-Macaulay, and in particular Cohen-Macaulay over $\Z$. The link of each of its faces, the empty face included, is homotopy equivalent to a wedge of spheres of the dimension of the link.
> \begin{enumerate}
> \item Let $F=R^j$ with $j\in\Z$, and let $s\ge0$ be the multiplicity of $e^{-2\pi\ii j/(h+2)}$ as an eigenvalue of $w$. Then $K(F,w)$ has the dimension $s-1$ and is homotopy equivalent to a wedge of $(h+1)^s$ spheres of this dimension. So $\Ht_{s-1}(K(F,w);\Z)$ is a free abelian group of rank $(h+1)^s$.
> \item Let $F$ be a reflection, and let $d=\dim\ker(w^2-1)$. There is a triangulation of the sphere $S^{d-1}$ whose vertex set is the disjoint union of two sets $P_1$ and $P_2$, such that the subcomplexes induced on $P_1$ and on $P_2$ are isomorphic to $K(F,w)$ and to $K(R^{-1}F,w)$. So these two complexes are Alexander dual. The sum of their dimensions is $d-2$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Solution.Theorem_Main`, the whole theorem in one statement (`ClusterFan.Challenge.Theorem_Main`, in `ClusterFan/Challenge.lean`), proof in `ClusterFan/MainTheorems/Dihedral.lean`
- `ClusterFan.Main_Theorem_a`, proof in `Library/Steps/Fangapb.lean`
- `ClusterFan.Main_Theorem_b`, proof in `Library/Steps/Reflx.lean`
- `ClusterFan.Main_Theorem_c`, proof in `Library/Steps/Fandih.lean`
- `ClusterFan.Main_Theorem_d`, proof in `Library/Steps/Rothty.lean`
- `ClusterFan.Dihedral_homotopy`, proof in `Library/Steps/Reflhcm.lean`

Note: the homotopy Cohen-Macaulay property and the wedges for the links, for all elements of the dihedral group: Dihedral_homotopy.

Reader's comparison of `ClusterFan.Solution.Theorem_Main`: **MATCH**. Two AI readers of two model families compared the statement with the printed text; `READERS.md` has the reports.

Hypotheses: no published theorem is assumed.

<a id="fan-a"></a>
## Theorem A of the fan paper (sign law)

Printed text (label `thm:A`):

> Let $C$ and $D$ be clusters. Then $\det(G_{ab})\neq0$, and for every real $\theta$ with $0<\theta<\pi/(h+1)$ the determinant
> \[
> \det\bigl(\sin(\theta E_{ab})\,G_{ab}\bigr)_{a\in C,\,b\in D}
> \]
> is not zero and has the sign of $\det(G_{ab})$. For every $W$ there is a pair $(C,D)$ for which the determinant is zero at $\theta=\pi/(h+1)$.

Status: formal proof.

Lean:

- `ClusterFan.Solution.Theorem_A`, the whole theorem in one statement (`ClusterFan.Challenge.Theorem_A`, in `ClusterFan/Challenge.lean`), proof in `ClusterFan/MainTheorems/SignLaw.lean`
- `ClusterFan.Theorem_A`, proof in `Library/Steps/Fandet.lean`
- `ClusterFan.Printed_Theorem_4_11_and_Theorem_A`, proof in `Library/Steps/PrintPhase.lean`

Note: part (5) of Printed_Theorem_4_11_and_Theorem_A has the theorem with the printed proof.

Reader's comparison of `ClusterFan.Solution.Theorem_A`: **MATCH**. Two AI readers of two model families compared the statement with the printed text; `READERS.md` has the reports.

Reader's comparison of `ClusterFan.Printed_Theorem_4_11_and_Theorem_A`: **EQUAL**. Part (5), with the sharp case in part (6).

Hypotheses: no published theorem is assumed.

<a id="fan-1-1"></a>
## Definition 1.1 of the fan paper

Printed text (label `def:linked-intro`):

> Let $v=[x;y]$ and $v'=[x';y']$ be vertices of $\CPF(W)$, written with places such that $-1\le t_{x'}-t_x\le h+1$. The ordered pair $(v,v')$ is \emph{linked} if there is $g\in W$ with $y=gl_x$ and $y'=gl_{x'}$. By Lemma 5.2 this does not depend on the choice of the places.

Status: definition, nothing to prove.

Note: a definition; it is part of the Lean statements that use it.

<a id="fan-1-2"></a>
## Definition 1.2 of the fan paper

Printed text (label `def:fan-intro`):

> The \emph{doubled cluster fan} $\Fan=\Fan(W)$ is the set of the cones spanned by the vectors $\rho_1(v)$, $v\in A$, and $\rho_2(v')$, $v'\in A'$, for all facets $A$ and $A'$ of $\CPF(W)$ such that every pair $(v,v')$ with $v\in A$ and $v'\in A'$ is linked, together with all faces of these cones.

Status: definition, nothing to prove.

Note: a definition; it is part of the Lean statements that use it.

<a id="fan-b"></a>
## Theorem B of the fan paper

Printed text (label `thm:B`):

> Let $W$ be a finite irreducible reflection group of rank $n$.
> \begin{enumerate}
> \item $\Fan$ is a complete simplicial fan in $\VC\cong\R^{2n}$, with $|W|\Cat(W)^2$ maximal cones, where $\Cat(W)$ is the number of clusters. The vectors $\rho_1(v)$ and $\rho_2(v)$ span pairwise different rays, and each of these rays is a cone of $\Fan$.
> \item Let $A$ be a set of vertices of $\CPF(W)$. For $\nu=1$ and for $\nu=2$, the vectors $\rho_\nu(v)$, $v\in A$, span a cone of $\Fan$ if and only if $A$ is a face of $\CPF(W)$.
> \item $\Fan$ is invariant under the maps $z\mapsto wz$, $w\in W$, under $z\mapsto\zeta z$ and under $z\mapsto\overline z$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Solution.Theorem_B`, the whole theorem in one statement (`ClusterFan.Challenge.Theorem_B`, in `ClusterFan/Challenge.lean`), proof in `ClusterFan/MainTheorems/DoubledFan.lean`
- `ClusterFan.Theorem_B_a`, proof in `Library/Steps/Fancount.lean`
- `ClusterFan.Theorem_B_b`, proof in `Library/Steps/Fanpairs.lean`
- `ClusterFan.Theorem_B_c`, proof in `Library/Steps/Fanlink.lean`
- `ClusterFan.Theorem_B_d`, proof in `Library/Steps/Fanzeta.lean`
- `ClusterFan.Printed_Theorem_B_1`, part (1), with the printed proof, proof in `Library/Steps/PrintFan.lean`

Note: Printed_Theorem_B_1 is part (1) for m = 1, with the steps of the printed proof.

Reader's comparison of `ClusterFan.Solution.Theorem_B`: **MATCH**. Two AI readers of two model families compared the statement with the printed text; `READERS.md` has the reports.

Reader's comparison of `ClusterFan.Printed_Theorem_B_1`: **EQUAL**. Part (1) of the theorem. Lean adds that the function and the dual basis exist, and it writes the linked relation with positive multiples of the weights and with an alternating word that is shorter by one factor, which acts trivially; it is the same relation.

Hypotheses: no published theorem is assumed.

<a id="fan-c"></a>
## Theorem C of the fan paper (reflections)

Printed text (label `thm:C`):

> Let $w\in W$ and $d=\dim\ker(w^2-1)$. There is a complete simplicial fan in a real space of dimension $d$ whose set of rays is the disjoint union of two subsets $P_1$ and $P_2$, such that the subcomplex induced on $P_\nu$ is isomorphic to $\Orb_{S_\nu\circ w}(\CPF(W))$ for $\nu=1,2$. Hence
> \[
> \Ht_i\bigl(\Orb_{S_1\circ w}(\CPF(W));\Z\bigr)\cong\Ht^{d-2-i}\bigl(\Orb_{S_2\circ w}(\CPF(W));\Z\bigr)\qquad\text{for all }i.
> \]
> Both orbit complexes are pure and homotopy Cohen-Macaulay, and in particular Cohen-Macaulay over $\Z$. The link of each of their faces, the empty face included, is homotopy equivalent to a wedge of spheres of the dimension of the link. The sum of the dimensions of the two complexes is $d-2$.

Status: formal proof.

Lean:

- `ClusterFan.Solution.Theorem_C`, the whole theorem in one statement (`ClusterFan.Challenge.Theorem_C`, in `ClusterFan/Challenge.lean`), proof in `ClusterFan/MainTheorems/Reflections.lean`
- `ClusterFan.Theorem_C`, proof in `Library/Steps/Fanjoin.lean`
- `ClusterFan.Reflections_homotopy`, proof in `Library/Steps/Reflhcm.lean`

Note: the homotopy Cohen-Macaulay property and the wedges for the links: Reflections_homotopy.

Reader's comparison of `ClusterFan.Solution.Theorem_C`: **MATCH**. Two AI readers of two model families compared the statement with the printed text; `READERS.md` has the reports.

Hypotheses: no published theorem is assumed.

<a id="fan-d"></a>
## Theorem D of the fan paper (rotations)

Printed text (label `thm:D`):

> Let $H$ be a set of pairs $(j,w)$ with $j\in\Z$ and $w\in W$. Let
> \[
> E=\bigl\{z\in\VC:\ wz=e^{-2\pi\ii j/(h+2)}z\ \text{ for all }(j,w)\in H\bigr\},\qquad s=\dim_\C E ,
> \]
> and let $K$ be the orbit complex on $\CPF(W)$ of the group generated by the maps $R^j\circ w$, $(j,w)\in H$.
> \begin{enumerate}
> \item $K$ is pure of dimension $s-1$ and homotopy Cohen-Macaulay: for each face $A$ of $K$, the empty face included, the link of $A$ in $K$ is $(\dim\lk_KA-1)$-connected. In particular $K$ is Cohen-Macaulay over $\Z$.
> \item $\Ht_{s-1}(K;\Z)$ is a free abelian group of rank $(h+1)^s$, and $\Ht_i(K;\Z)=0$ for all $i\neq s-1$. So $\widetilde\chi(K)=-(-h-1)^s$. The complex $K$ is homotopy equivalent to a wedge of $(h+1)^s$ spheres of dimension $s-1$.
> \item Let $g=R^k\circ u$ with $k\in\Z$ and $u\in W$. Suppose that for each $(j,w)\in H$ there is $(j',w')\in H$ with $(R^j\circ w)\circ g=g\circ(R^{j'}\circ w')$. Then $g$ permutes the vertices of $K$ and induces a map on $\Ht_{s-1}(K;\Z)$, and the trace of this map is
> \[
> (-1)^s(-h-1)^d,\qquad d=\dim_\C\bigl\{z\in E:\ uz=e^{-2\pi\ii k/(h+2)}z\bigr\} .
> \]
> \item There is a pair $(j,w)\in\Z\times W$, which need not be in $H$, with the following properties: $K=\Orb_{R^j\circ w}(\CPF(W))$; $E=\ker\bigl(w-e^{-2\pi\ii j/(h+2)}\bigr)$; and a face $\tau$ of $\CPF(W)$ satisfies $(R^{j'}\circ w')(\tau)=\tau$ for all $(j',w')\in H$ if and only if $(R^j\circ w)(\tau)=\tau$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Solution.Theorem_D`, the whole theorem in one statement (`ClusterFan.Challenge.Theorem_D`, in `ClusterFan/Challenge.lean`), proof in `ClusterFan/MainTheorems/Rotations.lean`
- `ClusterFan.Theorem_D_a`, proof in `Library/Steps/Fangapb.lean`
- `ClusterFan.Theorem_D_b`, proof in `Library/Steps/Rothty.lean`

Reader's comparison of `ClusterFan.Solution.Theorem_D`: **MATCH**. Two AI readers of two model families compared the statement with the printed text; `READERS.md` has the reports.

Hypotheses: no published theorem is assumed.

<a id="fan-2-1"></a>
## Lemma 2.1 of the fan paper

Printed text (label `lem:N`):

> Let $x$ and $y$ be places.
> \begin{enumerate}
> \item If $0\le t_x-t_y\le h-1$, then $\ip{d_x}{l_y}\ge0$. If $t_x=t_y$, then $\ip{d_x}{l_y}=\delta_{xy}$.
> \item $d_{x[1]}=-d_x$, $l_{x[1]}=-l_x$, $d_{x^+}=\gamma d_x$, $l_{x^+}=\gamma l_x$, $d_{\sh x}=-\gamma d_x$ and $l_{\sh x}=-\gamma l_x$. If $1\le t_y-t_x\le h$, then $\ip{d_x}{l_y}\le0$.
> \item $\ip{d_x}{l_y}=0$ if $t_y-t_x=1$, if $t_x-t_y=h-1$, and if $t_y-t_x=h+1$.
> \item $d_x=l_x-l_{x^+}=(1-\gamma)l_x$, and $\ip{d_x}{l_y}=-\ip{d_y}{l_{x^+}}$. In particular $\ip{d_x}{l_{y^+}}=-\delta_{xy}$ if $t_x=t_y$.
> \item For $x=(t,i)$ we have $d_{x^+}+d_x=\sum_{j\in I_{t+1}}\Gamma_{ij}d_{(t+1,j)}$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_2_1`, proof in `Library/Steps/Fanplace.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-2-2"></a>
## Definition 2.2 of the fan paper

Printed text (label `def:frame`):

> For $s\in\Z$, \emph{frame $s$} is the simple system $\{F_s\alpha_i:i\in I\}$. The \emph{coordinates} of $v\in V$ in frame $s$ are the numbers $\ip v{F_s\omega_i}$. We write $v\ge0$ in frame $s$ if all of them are $\ge0$.

Status: definition, nothing to prove.

Note: a definition; it is part of the Lean statements that use it.

<a id="fan-2-3"></a>
## Definition 2.3 of the fan paper

Printed text (label `def:compat`):

> Let $a\neq b$ be $m$-labels. Choose lifts $x$ of one of them and $y$ of the other with $0\le t_x-t_y\le L-1$. The $m$-labels are \emph{compatible} if $\bk yx=0$. An \emph{$m$-cluster} is a maximal set of pairwise compatible $m$-labels. For $m=1$ we say \emph{cluster}.

Status: definition, nothing to prove.

Note: a definition; it is part of the Lean statements that use it.

<a id="fan-2-4"></a>
## Lemma 2.4 of the fan paper

Printed text (label `lem:roots`):

> For a place $x$ with $0\le t_x\le h+1$ put $\beta(x)=c_0d_x$. Then $\beta$ is a bijection from these places onto the almost positive roots, $t_x$ is the position of $\beta(x)$ defined in Section 1.2, and $l_x=\lambda_{\beta(x)}$. It carries compatibility to the compatibility of Fomin and Zelevinsky, and the map $x\mapsto x^+$ on the labels to the product $\tau_1\tau_0$ of their two involutions, where $\tau_0$ belongs to the class $I_0$ and $\tau_1$ to the class $I_1$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_2_4`, proof in `Library/Steps/Fanjoin.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-2-5"></a>
## Theorem 2.5 of the fan paper (the cluster fan)

Printed text (label `thm:fan`):

> Let $s\in\Z$. For a set $B$ of pairwise compatible labels let $\pos_s(B)$ be the cone spanned by the roots $d_z$, for the lifts $z$ of the labels of $B$ with $s-1\le t_z\le s+h$. These cones form a complete simplicial fan in $V$, and different sets $B$ give different cones. Each cluster has $n$ labels.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_2_5`, proof in `Library/Steps/Fanrest.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-2-6"></a>
## Lemma 2.6 of the fan paper

Printed text (label `lem:tri`):

> Let $m\ge1$, and let $Z$ be a set of lifts of pairwise compatible $m$-labels, one lift for each, in a window of $L=mh+2$ consecutive times. Let $v=\sum_{z\in Z}g_zd_z$ and $a\in Z$.
> \begin{enumerate}
> \item If $g_z=0$ for all $z\in Z$ with $t_z>t_a$, then $g_a=\ip v{l_a}$.
> \item If $g_z=0$ for all $z\in Z$ with $t_z<t_a$, then $g_a=-\ip v{l_{a^+}}$.
> \end{enumerate}
> In particular the roots $d_z$, $z\in Z$, are linearly independent, and so are the vectors $l_z$, $z\in Z$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_2_6`, proof in `Library/Steps/Fanplace.lean`
- `ClusterFan.Lemma_11_3`, proof in `Library/Steps/Viii11m.lean`

Note: m = 1: Lemma_2_6; m >= 2: the last part of Lemma_11_3 (clause S113).

Hypotheses: no published theorem is assumed.

<a id="fan-2-7"></a>
## Lemma 2.7 of the fan paper

Printed text (label `lem:mlab`):

> \begin{enumerate}
> \item For each label $a$ of $\CPF^{(m)}(W)$ there is exactly one place $x$ with $t_x=p(a)$ and $l_x=\varepsilon(a)\lambda_a$, and $c_0d_x$ is $1$ or $-1$ times the root of $a$. The map $a\mapsto x$ is a bijection onto the places at the times $0,\dots,mh+1$, and so onto the $m$-labels. Two different labels are compatible if and only if their $m$-labels are compatible.
> \item Each set of pairwise compatible $m$-labels is contained in an $m$-cluster, and each $m$-cluster has $n$ elements. In particular, if $0\le t_y\le t_x\le mh+1$ and $\bk yx=0$, then one $m$-cluster contains the $m$-labels of $x$ and $y$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_3`, proof in `Library/Steps/Viii11m.lean`
- `ClusterFan.Lemma_2_4`, proof in `Library/Steps/Fanjoin.lean`
- `ClusterFan.Theorem_2_5`, proof in `Library/Steps/Fanrest.lean`
- `ClusterFan.Cut_spaces_m`, proof in `Library/Steps/Mlweak.lean`

Note: m >= 2: Lemma_11_3; m = 1: Lemma_2_4 and Theorem_2_5, and clause LIFTS of Cut_spaces_m for the two readings of a cluster.

Reader's comparison of `ClusterFan.Cut_spaces_m`: **SAME**. Clause LIFTS says only this. Parts (1) and (2) of the lemma are not in this Lean theorem.

Hypotheses: no published theorem is assumed.

<a id="fan-2-8"></a>
## Lemma 2.8 of the fan paper (exchange relation)

Printed text (label `lem:next`):

> Let $m\ge1$, and let $N$ be a set of $n-1$ pairwise compatible $m$-labels. A \emph{complement} of $N$ is a place $b$ such that $N$ and the $m$-label of $b$ form an $m$-cluster. For each complement $b$, at the time $T$, there are a complement $b_1$ at a time $T_1$ with $T+2\le T_1\le T+h$ and numbers $c_e\ge0$ with
> \begin{equation}
> d_b+d_{b_1}=\sum_{e\in N,\,T<t_e<T_1}c_ed_e .
> \end{equation}
> We have $\bk b{b_1}=-1$, and no complement other than $b$ and $b_1$ has a time in $[T,T_1]$. The map $b\mapsto b_1$ is a bijection of the set of all complements.

Status: formal proof.

Lean:

- `ClusterFan.Exchange_lemma`, proof in `Library/Steps/Fanexch.lean`

Note: all m >= 1.

Reader's comparison of `ClusterFan.Exchange_lemma`: **SAME**. Each printed clause is there: the time bounds, the relation with c_e >= 0, the number -1, no other complement in [T, T_1], the bijection. Lean adds that i -> i* exists and is unique.

Hypotheses: no published theorem is assumed.

<a id="fan-3-1"></a>
## Lemma 3.1 of the fan paper

Printed text (label `lem:walk`):

> Let $s\le q\le s+h+2$, and let $a\in C$ be a lift with $s\le t_a\le s+h+1$. Then
> \[
> C_{q-1}C_{q-2}\cdots C_s\,l_a=\begin{cases}l_a&\text{if }q\le t_a,\\ \gamma l_a&\text{if }q>t_a .\end{cases}
> \]
> Hence $C_{s+h+1}\cdots C_{s+1}C_s=\gamma$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_3_1`, proof in `Library/Steps/Viii1step.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-3-2"></a>
## Lemma 3.2 of the fan paper (cut formula)

Printed text (label `lem:cut`):

> For $T-h-1\le s\le T+2$,
> \begin{align}
> y^s_C(b)&=\gamma l_b+\sum_{t_a\ge s}G_{ab}d_a=l_b-\sum_{t_a<s}G_{ab}d_a ,\\
> y^s_C(b)&=C_sC_{s+1}\cdots C_{T+1}\,\gamma l_b .
> \end{align}
> For $T-h-1\le s\le T+1$ this vector is also $F_s\,c^C_sc^C_{s+1}\cdots c^C_T\,\omega_j$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_3_2_a`, proof in `Library/Steps/Fancutf.lean`
- `ClusterFan.Lemma_3_2_b`, proof in `Library/Steps/Fanbru.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-3-3"></a>
## Lemma 3.3 of the fan paper

Printed text (label `lem:bruhat`):

> Let $u\le v$ in the Bruhat order of $W$, and $i,j\in I$. Then $\ip{\omega_i}{u\omega_j}\ge\ip{\omega_i}{v\omega_j}$. If equality holds, there is $g\in W$ with $g\omega_i=\omega_i$ and $gv\omega_j=u\omega_j$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_3_3`, proof in `Library/Steps/Fanbru.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-3-4"></a>
## Proposition 3.4 of the fan paper (truncation)

Printed text (label `prop:trunc`):

> Let $b=(T,j)$ and $y=(s,i)$ be places with $-1\le T-s\le h-1$, and let $d_b=\sum_aG_{ab}d_a$ over the lifts $a$ of $C$ in $[T-h,T+1]$. Then
> \[
> P=\sum_{t_a\ge s}G_{ab}\ip{d_a}{l_y}\ge0,\qquad Q=\sum_{t_a<s}G_{ab}\ip{d_a}{l_y}\ge0,\qquad P+Q=\ip{d_b}{l_y}.
> \]
> If $Q=0$, there is $g\in W$ with $g\,l_b=l_b$ and $g\,C_{T-h}\cdots C_{s-1}l_y=l_y$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_3_4`, proof in `Library/Steps/Fantrunc.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-3-5"></a>
## Lemma 3.5 of the fan paper

Printed text (label `lem:gram`):

> Let $b$ and $b'$ be lifts, in $[s,s+h+1]$, of two compatible labels or of one label. Then $\ip{y^s_C(b)}{y^s_C(b')}=\ip{l_b}{l_{b'}}$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_3_5`, proof in `Library/Steps/Viii1step.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-3-6"></a>
## Theorem 3.6 of the fan paper

Printed text (label `thm:sheet`):

> Let $C$ and $D$ be clusters and $s\in\Z$. There is exactly one element $r_s(C,D)\in W$ such that
> \[
> r_s(C,D)\,l_b=y^s_C(b)\qquad\text{for all lifts $b$ of $D$ in $[s,s+h+1]$.}
> \]

Status: formal proof.

Lean:

- `ClusterFan.Theorem_3_6_a`, proof in `Library/Steps/Fantrans.lean`
- `ClusterFan.Theorem_3_6_b`, proof in `Library/Steps/Fantwo.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-3-7"></a>
## Corollary 3.7 of the fan paper

Printed text (label `cor:flip-r`):

> Let $D=E\cup\{x\}$ and $D'=E\cup\{x'\}$ differ by a flip, and let $x$ have a lift at the time $s$. Then $r_s(C,D')$ is $r_s(C,D)$ or $r_s(C,D)\,s_{d_x}$, where $s_{d_x}$ is the reflection in $d_x$.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_3_7`, proof in `Library/Steps/Fantwo.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-3-8"></a>
## Lemma 3.8 of the fan paper

Printed text (label `lem:r`):

> Let $r_s=r_s(C,D)$.
> \begin{enumerate}
> \item $r_s$ fixes $l_a$ for each lift $a\in C$ with $t_a=s$.
> \item $r_{s+1}=C_s\,r_s\,D_s$.
> \item For a lift $a\in C$ in $[s,s+h+1]$, $r_s^{-1}l_a=D_sD_{s+1}\cdots D_{t_a-1}l_a$. This vector depends only on $a$, $D$ and $s$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_3_8`, proof in `Library/Steps/Fantwo.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-3-9"></a>
## Lemma 3.9 of the fan paper (window lemma)

Printed text (label `lem:window`):

> Let $w\in\cH$ be a combination of vectors $\wt a$ with $s-h\le t_a\le s+h$. If $X(w)=0$ and $Y^s(w)=0$, then $w=0$. If $m\ge2$, then $X(w)=0$ is enough.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_3_9`, proof in `Library/Steps/Fantwo.lean`
- `ClusterFan.Cut_spaces_m`, proof in `Library/Steps/Mlweak.lean`

Note: m = 1: last clause of Lemma_3_9; m >= 2: clause WINDOW of Cut_spaces_m, where X(w) = 0 is enough.

Reader's comparison of `ClusterFan.Cut_spaces_m`: **STRONGER**. X(w) = 0 is enough, as printed. Lean gives it for the vectors l and also for the vectors d. m = 1 is not in this Lean theorem.

Hypotheses: no published theorem is assumed.

<a id="fan-3-10"></a>
## Lemma 3.10 of the fan paper

Printed text (label `lem:kernel`):

> Let $m=1$, and let $b$ be a lift of $D$ in $[s,s+h+1]$. Then $Y^s(\wt b)=y^s_C(b)=r_s(C,D)\,l_b$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_3_9`, proof in `Library/Steps/Fantwo.lean`

Note: part of Lemma_3_9.

Hypotheses: no published theorem is assumed.

<a id="fan-3-11"></a>
## Proposition 3.11 of the fan paper

Printed text (label `prop:inverse`):

> Let $m\ge1$, and let $C$ and $D$ be $m$-clusters that satisfy (3.6). For each lift $a$ of an $m$-label of $C$, $\wt a=\sum_bK_{ba}\,\wt b$. The vectors $\wt b$, for all lifts $b$ of the $m$-labels of $D$, form a basis of $\cH$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_3_10`, proof in `Library/Steps/Fanchar.lean`
- `ClusterFan.Lemma_11_7`, proof in `Library/Steps/Viii11m.lean`
- `ClusterFan.Cut_spaces_m`, proof in `Library/Steps/Mlweak.lean`

Note: m = 1: Proposition_3_10; m >= 2: clause MATW of Cut_spaces_m for all pairs with condition (1); Lemma_11_7 for linked pairs.

Reader's comparison of `ClusterFan.Cut_spaces_m`: **STRONGER**. Inversion and basis for all pairs with (1), as printed. Lean adds the supports, the shift invariance and the matrix form. m = 1 is not in this Lean theorem.

Hypotheses: no published theorem is assumed.

<a id="fan-3-12"></a>
## Corollary 3.12 of the fan paper

Printed text (label `cor:GK`):

> Let $m=1$. Then $G(z)K(z^{-1})=1$. In particular $\det(G_{ab})\ne0$, and $\det G(z)=\det(G_{ab})\,z^e$ for an integer $e$.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_3_11_a`, proof in `Library/Steps/Fantwo.lean`
- `ClusterFan.Corollary_3_11_b`, proof in `Library/Steps/Fandet.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-3-13"></a>
## Lemma 3.13 of the fan paper (time reversal)

Printed text (label `lem:reversal`):

> Let $m\ge1$, and let $C$ and $D$ be $m$-clusters that satisfy (3.6). Let $\overline C$ and $\overline D$ be the images of $C$ and $D$ under $x\mapsto\bar x$. Then $\overline C$ and $\overline D$ are $m$-clusters, and the pair $(\overline D,\overline C)$ satisfies (3.6). Its numbers $G'_{\bar b\bar a}$ are $G'_{\bar b\bar a}=K_{ba}$ for the lifts $a\in C$ and $b\in D$ with $0\le t_b-t_a\le L-1$.

Status: formal proof.

Lean:

- `ClusterFan.Reversal`, proof in `Library/Steps/Fanmrev.lean`

Note: all m >= 1.

Reader's comparison of `ClusterFan.Reversal`: **STRONGER**. The printed statement is there in full. Lean adds the same law with G and K exchanged, and for m >= 2 the inversion formula.

Hypotheses: no published theorem is assumed.

<a id="fan-3-14"></a>
## Lemma 3.14 of the fan paper

Printed text (label `lem:expflip`):

> Let $D=E\cup\{x\}$ and $D'=E\cup\{x'\}$ differ by a flip, and choose lifts with $t_x\le t_{x'}<t_x+h+2$. Then $2\le t_{x'}-t_x\le h$, and there are numbers $m_e\ge0$ with
> \[
> d_x+d_{x'}=\sum_em_ed_e ,
> \]
> where $e$ runs over the lifts of $E$ with $t_x<t_e<t_{x'}$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_3_12_a`, proof in `Library/Steps/Viii1step.lean`
- `ClusterFan.Lemma_3_12_b`, proof in `Library/Steps/Fanflip.lean`
- `ClusterFan.Lemma_10_1_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Lemma_10_1_b`, proof in `Library/Steps/Viii10a.lean`
- `ClusterFan.Lemma_10_1_c`, proof in `Library/Steps/Viii10b.lean`
- `ClusterFan.Lemma_10_1_d`, proof in `Library/Steps/Fliso6.lean`
- `ClusterFan.Exchange_lemma`, proof in `Library/Steps/Fanexch.lean`

Note: the coefficient -1 and the signs m_e >= 0 are in Lemma_10_1_a, Lemma_10_1_b, Lemma_10_1_c and Lemma_10_1_d and in Exchange_lemma.

Hypotheses: no published theorem is assumed.

<a id="fan-3-15"></a>
## Proposition 3.15 of the fan paper

Printed text (label `prop:flip`):

> In the situation of Lemma 3.14, one of the following equations holds in $\cH$:
> \[
> \wt x+\wt{x'}=\sum_em_e\wt e\qquad\text{or}\qquad\wt{x'}+\wt{\sh x}=\sum_em'_e\wt e .
> \]
> Here the $m_e$ are those of Lemma 3.14, and $d_{x'}+d_{\sh x}=\sum_em'_ed_e$ is the equation of Lemma 3.14 for the lifts $x'$ and $\sh x$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_3_13`, proof in `Library/Steps/Viii1step.lean`
- `ClusterFan.Lemma_10_1_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Lemma_10_1_b`, proof in `Library/Steps/Viii10a.lean`
- `ClusterFan.Lemma_10_1_c`, proof in `Library/Steps/Viii10b.lean`
- `ClusterFan.Lemma_10_1_d`, proof in `Library/Steps/Fliso6.lean`

Note: the coefficient -1 and the signs are in Lemma_10_1_a, Lemma_10_1_b, Lemma_10_1_c and Lemma_10_1_d.

Hypotheses: no published theorem is assumed.

<a id="fan-3-16"></a>
## Theorem 3.16 of the fan paper

Printed text (label `thm:orient`):

> For all clusters $C$ and $D$, $\sgn\det(G_{ab})_{a\in C,\,b\in D}=o(C)\,o(D)$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_3_14`, proof in `Library/Steps/Fandet.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-4-1"></a>
## Lemma 4.1 of the fan paper

Printed text (label `lem:canon`):

> Let $v\ge0$ in frame $s$, and let $v=\sum_ze_zd_z$ be its canonical decomposition in the window of frame $s$.
> \begin{enumerate}
> \item All $z$ satisfy $s\le t_z\le s+h-1$.
> \item If also $v\ge0$ in frame $s+1$, then all $z$ satisfy $s+1\le t_z\le s+h-1$, and this is also the canonical decomposition of $v$ in the window of frame $s+1$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_4_1_a`, proof in `Library/Steps/Fanplace.lean`
- `ClusterFan.Lemma_4_1_b`, proof in `Library/Steps/Fancone.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-4-2"></a>
## Lemma 4.2 of the fan paper

Printed text (label `lem:sublinear`):

> $N_y$ and $N_y^*$ are sublinear on the cone $\{v:v\ge0\text{ in frame }s\}$: they are positively homogeneous and satisfy $N(v+v')\le N(v)+N(v')$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_4_2`, proof in `Library/Steps/Fancone.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-4-3"></a>
## Lemma 4.3 of the fan paper

Printed text (label `lem:pieces`):

> Let $v=\sum_jc_jd_{x_j}$ with $c_j\ge0$ and $s\le t_{x_j}\le s+h-1$, and let $v=\sum_ze_zd_z$ be the canonical decomposition of $v$ in the window of frame $s$. Let $y$ be any place. If $\ip{d_{x_j}}{l_y}\le0$ for all $j$, then $\ip{d_z}{l_y}\le0$ for all $z$. The same holds with $\ge$ and with $=$ in the place of $\le$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_9`, proof in `Library/Steps/Viii11c.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-4-4"></a>
## Proposition 4.4 of the fan paper

Printed text (label `prop:mchar`):

> Let $m\ge1$, and let $C$ and $D$ be $m$-clusters that satisfy (3.6). As polynomials in $\mu$,
> \[
> \det\bigl([E_{ab}]_\mu\,G_{ab}\bigr)=\det(G_{ab})\cdot\det(\mu-\Mo) .
> \]
> If $m\ge2$, then for all real numbers $q$, as polynomials in $\mu$,
> \[
> \det\bigl(([E_{ab}]_\mu+q\,[E_{ab}-1]_\mu)\,G_{ab}\bigr)=\det(G_{ab})\cdot\det\bigl(\mu+q-\Up-\Dn-q\,\Up\Dn\bigr) .
> \]

Status: formal proof.

Lean:

- `ClusterFan.Proposition_4_3_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Proposition_4_3_b`, proof in `Library/Steps/Fanchar.lean`
- `ClusterFan.Proposition_4_3_c`, proof in `Library/Steps/Fanelem.lean`
- `ClusterFan.Proposition_11_8`, proof in `Library/Steps/Viii11m.lean`
- `ClusterFan.Characteristic_polynomial_m`, proof in `Library/Steps/FanPhaseB.lean`
- `ClusterFan.Cut_spaces_m`, proof in `Library/Steps/Mlweak.lean`
- `ClusterFan.Printed_steps_of_Sections_4_and_5`, proof in `Library/Steps/PrintSteps.lean`

Note: m = 1: first equation, Proposition_4_3_a, Proposition_4_3_b and Proposition_4_3_c; m >= 2: both equations for all pairs with condition (1), Characteristic_polynomial_m; second equation for every q and every m >= 1, with the printed proof: clause (1) of Printed_steps_of_Sections_4_and_5.

Reader's comparison of `ClusterFan.Cut_spaces_m`: **SAME**. See `ClusterFan.Characteristic_polynomial_m`.

Reader's comparison of `ClusterFan.Characteristic_polynomial_m`: **SAME**. Second equation for all real q and mu; q = 0 is the first equation. Equality at all real mu is equality of polynomials. Lean also states that the operators exist and are unique. m = 1 is not in this Lean theorem.

Reader's comparison of `ClusterFan.Printed_steps_of_Sections_4_and_5`: **EQUAL**. The second equation, for every `m`. Condition (3.6) is a hypothesis for every `m`; for `m = 1` it is always true, and the Lean theorem has this too.

Hypotheses: no published theorem is assumed.

<a id="fan-4-5"></a>
## Definition 4.5 of the fan paper

Printed text (label `def:mX`):

> Let $X_s$ be the set of the places $x$ with $s\le t_x\le s+h-1$ and the following properties.
> \begin{enumerate}
> \item[(X1)] $\ip{d_x}{l_a}=0$ for all lifts $a$ of $C$ with $s\le t_a\le s+L-h-2$.
> \item[(X2)] $\ip{d_x}{l_{a^+}}\ge0$ for all lifts $a$ of $C$ with $s-h-1\le t_a\le s-1$.
> \item[(X3)] $\ip{d_x}{l_b}=0$ for all lifts $b$ of $D$ with $s+h+2\le t_b\le s+L-1$.
> \item[(X4)] $\ip{d_x}{l_b}\ge0$ for all lifts $b$ of $D$ with $s\le t_b\le s+h+1$.
> \end{enumerate}
> Let $\cK_s\subset V$ be the cone spanned by the $d_x$, $x\in X_s$.

Status: definition, nothing to prove.

Lean, theorems that belong to this definition:

- `ClusterFan.Definition_11_10`, proof in `Library/Steps/Viii11c.lean`
- `ClusterFan.Cut_spaces_m`, proof in `Library/Steps/Mlweak.lean`

Note: definition; clause BRIDGE of Cut_spaces_m shows that the forms for m = 1 and for m >= 2 agree at m = 1.

Reader's comparison of `ClusterFan.Cut_spaces_m`: **SAME**. A definition. The Lean set X(s) has the printed (X1) to (X4). BRIDGE shows that it agrees with the m = 1 form.

<a id="fan-4-6"></a>
## Lemma 4.6 of the fan paper

Printed text (label `lem:mX`):

> Let $x\in X_s$.
> \begin{enumerate}
> \item $d_x\in\cV_s$.
> \item If $t_x=s$, then $x\in D$ and $\Up d_x=0$. If $t_x=s+h-1$, then $\Dn d_x=0$.
> \item Let $m\ge2$. Then $\ip{d_x}{l_{a^+}}=0$ for all lifts $a$ of $C$ with $t_a=s-h-1$, and $\ip{d_x}{l_b}=0$ for all lifts $b$ of $D$ with $t_b\in\{s+h,s+h+1\}$. If $t_x=s+h-1$, then $x[-1]\in C$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_4_6`, proof in `Library/Steps/Fancuts.lean`
- `ClusterFan.Lemma_4_7_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Lemma_4_7_b`, proof in `Library/Steps/Fancone.lean`
- `ClusterFan.Lemma_4_7_c`, proof in `Library/Steps/Fancuts.lean`
- `ClusterFan.Lemma_11_11`, proof in `Library/Steps/Viii11c.lean`
- `ClusterFan.Cut_spaces_m`, proof in `Library/Steps/Mlweak.lean`
- `ClusterFan.Printed_steps_of_Sections_4_and_5`, proof in `Library/Steps/PrintSteps.lean`

Note: m = 1: Lemma_4_6 and Lemma_4_7_a, Lemma_4_7_b and Lemma_4_7_c for (1) and (2); m >= 2: clause CUTW of Cut_spaces_m; all three parts for every m >= 1: clause (2) of Printed_steps_of_Sections_4_and_5.

Reader's comparison of `ClusterFan.Cut_spaces_m`: **SAME**. Parts (1), (2), (3), with x[-1] in C. m = 1 is not in this Lean theorem.

Reader's comparison of `ClusterFan.Printed_steps_of_Sections_4_and_5`: **EQUAL**. Every `m`. Lean adds that the relation vectors and the projections exist and are unique.

Hypotheses: no published theorem is assumed.

<a id="fan-4-7"></a>
## Proposition 4.7 of the fan paper

Printed text (label `prop:mcones`):

> \begin{enumerate}
> \item $\Up\,\cK_s\subset\cK_{s+1}$ and $\Dn\,\cK_s\subset\cK_{s-1}$.
> \item Let $x\in X_s$. If $t_x\ge s+1$, then all places $z$ of the canonical decomposition of $\Up d_x$ in the window of frame $s$ satisfy $s+1\le t_z\le t_x$. If $t_x\le s+h-2$, then all places $z$ of the canonical decomposition of $\Dn d_x$ in this window satisfy $t_x\le t_z\le s+h-2$.
> \item Let $m\ge2$ and $x\in X_s$. If $t_x\ge s+1$, then $\Up d_x=d_x+\sum_{b\in D,\,t_b=s}m_bd_b$ with $m_b\ge0$, and the places $z$ in \textup{(2)} are in $X_{s+1}$ and satisfy $\ip{d_z}{l_{b^+}}=0$ for the lifts $b\in D$ with $t_b=s$. If $t_x\le s+h-2$, then $\Dn d_x=d_x+\sum_{a\in C,\,t_a=s-1}m_ad_{a[1]}$ with $m_a\ge0$, and the places $z$ in \textup{(2)} are in $X_{s-1}$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Proposition_4_8_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Proposition_4_8_b`, proof in `Library/Steps/Fancone.lean`
- `ClusterFan.Proposition_4_8_c`, proof in `Library/Steps/Fancuts.lean`
- `ClusterFan.Proposition_11_12`, proof in `Library/Steps/Viii11c.lean`
- `ClusterFan.Time_bounds`, proof in `Library/Steps/FanTimes.lean`
- `ClusterFan.Cut_spaces_m`, proof in `Library/Steps/Mlweak.lean`
- `ClusterFan.Printed_steps_of_Sections_4_and_5`, proof in `Library/Steps/PrintSteps.lean`

Note: (1): Proposition_4_8_a, Proposition_4_8_b and Proposition_4_8_c and clause CUTW; (2): Time_bounds, all m >= 1; (3): clause CUTW, m >= 2; (1) and (3) for every m >= 1: clause (3) of Printed_steps_of_Sections_4_and_5.

Reader's comparison of `ClusterFan.Cut_spaces_m`: **SAME**. All clauses of (3) are there, also the vanishing for b+ and the places in X(s+1), X(s-1). (1) for m = 1 is not in this Lean theorem.

Reader's comparison of `ClusterFan.Time_bounds`: **STRONGER**. Lean needs only that x is a place in the window, not x in X(s) (clause a). The window of the canonical decomposition is s - 1 to s + h in both texts.

Reader's comparison of `ClusterFan.Printed_steps_of_Sections_4_and_5`: **EQUAL**. Every `m`. Lean states only that the canonical decompositions exist; the claims hold for each decomposition.

Hypotheses: no published theorem is assumed.

<a id="fan-4-8"></a>
## Lemma 4.8 of the fan paper

Printed text (label `lem:mspan`):

> The cone $\cK_s$ spans $\cV_s$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_4_9`, proof in `Library/Steps/Fancuts.lean`
- `ClusterFan.Lemma_11_13`, proof in `Library/Steps/Viii11c.lean`
- `ClusterFan.Cut_spaces_m`, proof in `Library/Steps/Mlweak.lean`
- `ClusterFan.Printed_steps_of_Sections_4_and_5`, proof in `Library/Steps/PrintSteps.lean`

Note: m = 1: Lemma_4_9; m >= 2: clause CUTW of Cut_spaces_m; every m >= 1: clause (4) of Printed_steps_of_Sections_4_and_5.

Reader's comparison of `ClusterFan.Cut_spaces_m`: **SAME**. m = 1 is not in this Lean theorem.

Reader's comparison of `ClusterFan.Printed_steps_of_Sections_4_and_5`: **EQUAL**. Every `m`.

Hypotheses: no published theorem is assumed.

<a id="fan-4-9"></a>
## Lemma 4.9 of the fan paper

Printed text (label `lem:perron`):

> $\phi=\pi/h$, and $\rho_{i^*}=\rho_i$ for all $i\in I$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_4_10`, proof in `Library/Steps/Fanperron.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-4-10"></a>
## Theorem 4.10 of the fan paper

Printed text (label `thm:radius`):

> Let $m=1$. Every eigenvalue $\lambda$ of $\Mo$ on $\cV\otimes\C$ satisfies $|\lambda|\le2\cos(\pi/(h+1))$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_4_15_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Theorem_4_15_b`, proof in `Library/Steps/Fanchar.lean`
- `ClusterFan.Theorem_4_15_c`, proof in `Library/Steps/Fanelem.lean`
- `ClusterFan.Printed_Theorem_4_10`, proof in `Library/Steps/PrintRad.lean`

Note: Printed_Theorem_4_10 has the printed proof, for every m >= 1.

Reader's comparison of `ClusterFan.Printed_Theorem_4_10`: **STRONGER**. Lean has every `m`, with condition (3.6) for `m` at least 2; the printed theorem is the case `m = 1`.

Hypotheses: no published theorem is assumed.

<a id="fan-4-11"></a>
## Theorem 4.11 of the fan paper (sign law with a phase)

Printed text (label `wph:thm`):

> Let $m\ge1$, let $C$ and $D$ be $m$-clusters that satisfy (3.6), and let $\theta$ and $\tau$ be real numbers with
> \[
> \theta>0,\qquad\theta+\tau>0,\qquad(h+1)\theta+\tau<\pi .
> \]
> Then the determinant
> \[
> \det\bigl(\sin(\theta E_{ab}+\tau)\,G_{ab}\bigr)_{a\in C,\,b\in D}
> \]
> is not zero and has the sign of $\det(G_{ab})$. For $m=1$ the last two conditions are sharp in the following sense. For every $W$ there is a pair $(C,D)$ of clusters for which the determinant is $0$ for all real $\theta$ and $\tau$ with $\theta+\tau=0$, and there is a pair $(C,D)$ for which it is $0$ for all real $\theta$ and $\tau$ with $(h+1)\theta+\tau=\pi$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_4_17`, proof in `Library/Steps/Phaselaw.lean`
- `ClusterFan.Phase_law_m`, proof in `Library/Steps/FanPhaseB.lean`
- `ClusterFan.Theorem_11_16`, proof in `Library/Steps/Viii11m.lean`
- `ClusterFan.Printed_Theorem_4_11_and_Theorem_A`, proof in `Library/Steps/PrintPhase.lean`

Note: m = 1 and the two sharp cases: Theorem_4_17; m >= 2: Phase_law_m; every m >= 1 and the two sharp cases, with the printed proof: Printed_Theorem_4_11_and_Theorem_A.

Reader's comparison of `ClusterFan.Phase_law_m`: **SAME**. Nonzero and sign, same three conditions. m = 1 and the two sharp cases are not in this Lean theorem, so alone it is weaker than the printed theorem.

Reader's comparison of `ClusterFan.Printed_Theorem_4_11_and_Theorem_A`: **EQUAL**. The whole theorem. For `m = 1` Lean states it a second time for clusters of almost positive roots. It adds that the matrix `G` exists, is unique and has a determinant that is not zero.

Hypotheses: no published theorem is assumed.

<a id="fan-4-12"></a>
## Remark 4.12 of the fan paper

Printed text (label `rem:kappa`):

> For the pair $(C,D)$ at the end of the proof of Theorem 4.11, Proposition 4.4 gives $\det(\mu-\Mo)=([h+1]_\mu)^n$, a polynomial with the largest zero $2\cos(\pi/(h+1))$. So the bound of Theorem 4.10 is attained for every $W$.

Status: formal proof.

Lean:

- `ClusterFan.Remark_4_16_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Remark_4_16_b`, proof in `Library/Steps/Fanrest.lean`
- `ClusterFan.Remark_4_16_c`, proof in `Library/Steps/Fanchar.lean`
- `ClusterFan.Remark_4_16_d`, proof in `Library/Steps/Fanelem.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-4-13"></a>
## Proposition 4.13 of the fan paper

Printed text (label `prop:cutdim`):

> Let $C$ and $D$ be clusters, and let $r_s=r_s(C,D)$ for $s\in\Z$.
> \begin{enumerate}
> \item The map $\varrho$ is injective on $\cV_s$, and $\varrho(\cV_s)=(1-r_s)V$. So $\dim\cV_s$ is the least number of reflections of $W$ whose product is $r_s$, and $\det r_s=(-1)^{\dim\cV_s}$.
> \item $\dim\cV_{s+1}-\dim\cV_s$ is the number of the lifts of $C$ at the time $s$ minus the number of the lifts of $D$ at the time $s$.
> \item The degree of the polynomial $\det(\mu-\Mo)$ is
> \[
> \dim\cV=\sum_{p=0}^{h+1}\dim(1-r_p)V .
> \]
> For each $s\in\Z$ we also have $\dim\cV=\sum_bt_b-\sum_at_a+(h+2)\dim\cV_s$, where $a$ and $b$ run over the lifts of $C$ and of $D$ in $[s,s+h+1]$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Proposition_4_18`, proof in `Library/Steps/Ftcut.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-4-14"></a>
## Corollary 4.14 of the fan paper

Printed text (label `cor:coef`):

> Let $C$ and $D$ be clusters, let $\kappa=2\cos(\pi/(h+1))$, and let $m_0\ge\kappa$ be a real number. The polynomial
> \[
> \det\bigl([E_{ab}]_{m_0+x}\,G_{ab}\bigr)\big/\det(G_{ab})
> \]
> in $x$ is monic of degree $\dim\cV$, and all its coefficients are $\ge0$. If $m_0>\kappa$, then the coefficients of $x^k$ with $0\le k\le\dim\cV$ are all positive.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_4_19`, proof in `Library/Steps/Clockcoef.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-5-1"></a>
## Lemma 5.1 of the fan paper

Printed text (label `lem:cpf`):

> \begin{enumerate}
> \item $[C,g]_s=[C,gC_s]_{s+1}$. So the set $\{[C,g]_s:C,g\}$ does not depend on $s$.
> \item For a label $a$ with the place $x$ of Lemma 2.7 map the vertex $(a,y)$ to $[x;\varepsilon(a)y]$. This is a bijection from the vertices of $\CPF^{(m)}(W)$ onto the classes, and it carries the facets to the sets $[C,g]_0$. The vectors (2.5) are
> \begin{equation}
> \rho_1([x;y])=\zeta^{mt_x}y,\qquad\rho_2([x;y])=\zeta^{mt_x+1}y .
> \end{equation}
> \item Let $m=1$. Then $[C,g]_s=[C',g']_s$ only if $C=C'$ and $g=g'$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_5_1_a`, proof in `Library/Steps/Fanpairs.lean`
- `ClusterFan.Lemma_5_1_b`, proof in `Library/Steps/Fanjoin.lean`
- `ClusterFan.Lemma_11_4`, proof in `Library/Steps/Viii11m.lean`

Note: m = 1: Lemma_5_1_a and Lemma_5_1_b; m >= 2: Lemma_11_4.

Hypotheses: no published theorem is assumed.

<a id="fan-5-2"></a>
## Lemma 5.2 of the fan paper

Printed text (label `lem:linked`):

> Let $v=[x;y]$ and $v'=[b;y']$ be vertices of $\CPF(W)$, with places $x$ and $b$ such that $-1\le t_b-t_x\le h+1$. The pair $(v,v')$ is linked in the sense of Definition 1.1 if and only if there is $g\in W$ with $y=gl_x$ and $y'=gl_b$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_5_2`, proof in `Library/Steps/Fanlink.lean`

Note: the Lean statement compares the condition without places with the condition with places.

Hypotheses: no published theorem is assumed.

<a id="fan-5-3"></a>
## Remark 5.3 of the fan paper

Printed text:

> The condition can be stated without places. Let $v=(b,y)$ and $v'=(b',y')$ have the positions $p$ and $p'$. The pair $(v,v')$ is linked if and only if there are $g\in W$ and $i,i'\in I$ such that $y$ is a positive multiple of $g\omega_i$ and $y'$ is a positive multiple of $gu\omega_{i'}$. Here $u$ is the alternating product of $\max(|p'+1-p|-2,0)$ factors $c_0$ and $c_1$ whose first factor is the one that contains $s_i$. To see this, let $x=(p,i)$ and $x'=(p',i')$ be the places of $b$ and $b'$. A vector of $W\omega_i$ is a positive multiple of a vector $g\omega_k$ only for $k=i$ and the multiple $1$, because every orbit has one point in the closed dominant chamber. So we compare $W(\omega_i,u\omega_{i'})$ with $W(l_x,l_{x'})$ for $p'+1\ge p$, and with $W(l_x,\gamma l_{x'})$, the condition for $x$ and $\sh x'$, for $p'+1<p$. If $p'\ge p+1$, then $(l_x,l_{x'})=F_p(\omega_i,c_p\cdots c_{p'-2}\omega_{i'})$, as $c_{p'-1}$ fixes $\omega_{i'}$, and the product is $u$. If $p'=p$ or $p'=p-1$, then $(l_x,l_{x'})=F_{p'}(\omega_i,\omega_{i'})$. If $p'\le p-2$, then $(l_x,\gamma l_{x'})=F_{p'+2}(c_{p'+2}\cdots c_{p-2}\omega_i,\omega_{i'})\in W(\omega_i,c_{p-2}\cdots c_{p'+2}\omega_{i'})$, and again the product is $u$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_5_2`, proof in `Library/Steps/Fanlink.lean`

Note: the condition without places: Lemma_5_2.

Hypotheses: no published theorem is assumed.

<a id="fan-5-4"></a>
## Definition 5.4 of the fan paper

Printed text (label `def:mlinked`):

> Let $v$ and $v'$ be vertices of $\CPF^{(m)}(W)$. Let $x$ be a lift of the $m$-label of $v$, and let $x'$ be the lift of the $m$-label of $v'$ with $0\le t_{x'}-t_x\le L-1$. The ordered pair $(v,v')$ is \emph{linked} if there is $g\in W$ with $v=[x;gl_x]$ and $v'=[x';gl_{x'}]$, and if $t_{x'}-t_x\le h$ or $\bk x{x'}=0$. An ordered pair $(A,A')$ of facets is \emph{linked} if all pairs $(v,v')$ with $v\in A$ and $v'\in A'$ are linked.

Status: definition, nothing to prove.

Lean, theorems that belong to this definition:

- `ClusterFan.Definition_11_5_a`, proof in `Library/Steps/Viii11m.lean`
- `ClusterFan.Definition_11_5_b`, proof in `Library/Steps/Viii11c.lean`
- `ClusterFan.Definition_11_5_c`, proof in `Library/Steps/Viii11j.lean`

<a id="fan-5-5"></a>
## Definition 5.5 of the fan paper

Printed text (label `def:mfan`):

> For a linked pair $(A,A')$ of facets of $\CPF^{(m)}(W)$ let $\tau(A,A')$ be the cone spanned by the vectors $\rho_1(v)$, $v\in A$, and $\rho_2(v')$, $v'\in A'$. Let $\Fan_m$ be the set of all cones $\tau(A,A')$ and of all their faces. For $m=1$ this is the fan $\Fan$ of Definition 1.2.

Status: definition, nothing to prove.

Lean, theorems that belong to this definition:

- `ClusterFan.Definition_11_18`, proof in `Library/Steps/Viii11m.lean`

Note: a definition. Definition_11_18 has the fan of the linked pairs for m >= 2. For m = 1 the cones of the linked pairs of facets are in Linked_pairs, and Theorem_B_c compares the linked pairs with the relation that the Lean fan uses.

<a id="fan-5-6"></a>
## Lemma 5.6 of the fan paper

Printed text (label `lem:mlink`):

> Let $m\ge2$. Let $A$ be a facet over $C$ with the vectors $y_a$ and the elements $f_s$, and let $A'$ be a facet over $D$ with the vectors $y'_b$. The pair $(A,A')$ is linked if and only if the following two conditions hold.
> \begin{enumerate}
> \item $\bk ab=0$ for all lifts $a\in C$ and $b\in D$ with $h+1\le t_b-t_a\le L-1$, that is, $C$ and $D$ satisfy (3.6).
> \item $y'_b=f_{t_b-L+1}l_b$ for all lifts $b$ of $D$.
> \end{enumerate}
> If $(A,A')$ is linked, then for all lifts $a\in C$ and $b\in D$
> \begin{align}
> \ip{y_a}{y'_b}&=\ip{l_a}{l_b}&&\text{if }0\le t_b-t_a\le L-1,\\
> \ip{y_a}{y'_b}&=\ip{l_a}{l_b}-\bk ba&&\text{if }1\le t_a-t_b\le L.
> \end{align}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_6`, proof in `Library/Steps/Viii11m.lean`
- `ClusterFan.Printed_steps_of_Sections_4_and_5`, proof in `Library/Steps/PrintSteps.lean`

Note: Lemma_11_6 is for m >= 2; every m >= 1: clause (5) of Printed_steps_of_Sections_4_and_5.

Reader's comparison of `ClusterFan.Printed_steps_of_Sections_4_and_5`: **STRONGER**. Every `m`. Lean adds the vanishing of equation (3.7).

Hypotheses: no published theorem is assumed.

<a id="fan-5-7"></a>
## Proposition 5.7 of the fan paper

Printed text (label `prop:pairs`):

> Let $C$ and $D$ be clusters, $g,g'\in W$ and $s\in\Z$. All pairs $(v,v')$ with $v\in[C,g]_s$ and $v'\in[D,g']_s$ are linked if and only if $g'=g\,r_s(C,D)$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_5_3`, proof in `Library/Steps/Fanpairs.lean`
- `ClusterFan.Printed_Proposition_5_7`, proof in `Library/Steps/PrintTrn.lean`
- `ClusterFan.Printed_Propositions_5_7_to_5_10`, proof in `Library/Steps/PrintFive.lean`

Note: Printed_Proposition_5_7 has the printed proof, for every s; Printed_Propositions_5_7_to_5_10 has the case s = 0.

Reader's comparison of `ClusterFan.Printed_Proposition_5_7`: **EQUAL**.

Reader's comparison of `ClusterFan.Printed_Propositions_5_7_to_5_10`: **EQUAL**. Only the case `s = 0` and `g = 1`.

Hypotheses: no published theorem is assumed.

<a id="fan-5-8"></a>
## Proposition 5.8 of the fan paper

Printed text (label `prop:det`):

> Fix an orientation of the real vector space $\VC$. There is a sign $\varepsilon$ that depends only on $n$ and on this orientation such that, for all $C$, $D$, $g$ and all orders of the labels of $C$ and $D$, the determinant of the $2n$ vectors $(u_a)_{a\in C}$, $(v_b)_{b\in D}$ is not zero and has the sign $\varepsilon\,o(C)\,o(D)$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_5_4`, proof in `Library/Steps/Fanpairs.lean`
- `ClusterFan.Printed_Propositions_5_7_to_5_10`, proof in `Library/Steps/PrintFive.lean`

Note: Printed_Propositions_5_7_to_5_10 has a form of this proposition, with the steps of the printed proof; its comment names the differences.

Reader's comparison of `ClusterFan.Printed_Propositions_5_7_to_5_10`: **EQUAL**. Only a form of the proposition: the determinant to which the printed proof reduces it.

Hypotheses: no published theorem is assumed.

<a id="fan-5-9"></a>
## Proposition 5.9 of the fan paper

Printed text (label `prop:walls`):

> Let $B$ be the set of $2n-1$ vertices of the two copies that belongs to a wall of a maximal cone. There are exactly two maximal cones whose sets of vertices contain $B$. They lie on opposite sides of the hyperplane that the wall spans.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_5_5`, proof in `Library/Steps/Fanpairs.lean`
- `ClusterFan.Printed_Propositions_5_7_to_5_10`, proof in `Library/Steps/PrintFive.lean`

Note: Printed_Propositions_5_7_to_5_10 has a form of this proposition, with the steps of the printed proof; its comment names the differences.

Reader's comparison of `ClusterFan.Printed_Propositions_5_7_to_5_10`: **EQUAL**. Only a form of the proposition, for a wall that omits a vertex of the second copy.

Hypotheses: no published theorem is assumed.

<a id="fan-5-10"></a>
## Proposition 5.10 of the fan paper

Printed text (label `prop:mreal`):

> Let $m\ge1$, let $(A,A')$ be a linked pair of facets of $\CPF^{(m)}(W)$, and let
> \[
> P=\sum_{v\in A}\lambda_v\rho_1(v)+\sum_{v'\in A'}\mu_{v'}\rho_2(v'),\qquad\lambda_v,\mu_{v'}\ge0 .
> \]
> If $P\in V$, then $\rho_1(v)\in V$ for all $v$ with $\lambda_v>0$, and $\rho_2(v')\in V$ for all $v'$ with $\mu_{v'}>0$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_11_23`, proof in `Library/Steps/Viii11m.lean`
- `ClusterFan.Real_points_one`, proof in `Library/Steps/Fancomp.lean`
- `ClusterFan.Printed_Propositions_5_7_to_5_10`, proof in `Library/Steps/PrintFive.lean`

Note: m >= 2: Proposition_11_23; m = 1: Real_points_one; m = 1 with the printed proof: Printed_Propositions_5_7_to_5_10.

Reader's comparison of `ClusterFan.Real_points_one`: **SAME**. Lean states it for all faces, not only for facets; this is the same content. m >= 2 is not in this Lean theorem.

Reader's comparison of `ClusterFan.Printed_Propositions_5_7_to_5_10`: **EQUAL**. The case `m = 1`, written with imaginary parts.

Hypotheses: no published theorem is assumed.

<a id="fan-5-11"></a>
## Lemma 5.11 of the fan paper

Printed text (label `lem:morth`):

> Let $x$ be a place and $t\in\Z$. If $\bk yx=0$ for all places $y$ at the time $t$, then $t_x\equiv t+1$ modulo $h$. If $\bk xy=0$ for all places $y$ at the time $t$, then $t_x\equiv t-1$ modulo $h$. If $t=0$ in the first case, then $x=(1,j)[k]$ with $j\in I_1$ and $k\in\Z$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_24`, proof in `Library/Steps/Viii11c.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-5-12"></a>
## Lemma 5.12 of the fan paper

Printed text (label `lem:mstar`):

> Let $m\ge1$. Let $p=\sum_{i\in I}c_i\omega_i$ with $c_i>0$ for all $i$, and let $p\in\tau(A,A')$ for a linked pair $(A,A')$ of facets of $\CPF^{(m)}(W)$. Then the vectors $\omega_i$, $i\in I$, are among the $2n$ vectors that span $\tau(A,A')$, and there are signs $\epsilon_i\in\{1,-1\}$ such that the other $n$ vectors are the $\zeta^{\epsilon_i}\omega_i$. The pair $(A,A')$ is determined by these signs.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_25`, proof in `Library/Steps/Viii11c.lean`
- `ClusterFan.Star_one`, proof in `Library/Steps/Fancomp.lean`
- `ClusterFan.Lemma_5_6`, proof in `Library/Steps/Fanpairs.lean`

Note: m >= 2: Lemma_11_25; m = 1: Star_one.

Reader's comparison of `ClusterFan.Star_one`: **STRONGER**. Both printed claims are there. Lean adds that each sign vector occurs. Lean's (1/2) omega_i is the printed omega_i. m >= 2 is not in this Lean theorem.

Hypotheses: no published theorem is assumed.

<a id="fan-5-13"></a>
## Corollary 5.13 of the fan paper

Printed text (label `lem:real`):

> Let $m=1$, and let $p=\sum_{k\in I}c_k\omega_k$ with $c_k>0$ for all $k$. The maximal cones that contain $p$ are the $2^n$ cones spanned by the vectors $\omega_k$ and $\zeta^{\epsilon_k}\omega_k$, $k\in I$, with $\epsilon_k\in\{1,-1\}$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_5_7`, proof in `Library/Steps/Fanreal.lean`
- `ClusterFan.Star_one`, proof in `Library/Steps/Fancomp.lean`

Reader's comparison of `ClusterFan.Star_one`: **SAME**. (a), (b) and (c) together give exactly the 2^n cones.

Hypotheses: no published theorem is assumed.

<a id="fan-5-14"></a>
## Lemma 5.14 of the fan paper

Printed text (label `lem:mRS`):

> Let $m\ge1$.
> \begin{enumerate}
> \item The maps (5.8) are well defined automorphisms of the complex $\CPF^{(m)}(W)$ and commute with $W$. We have $S_1^2=S_2^2=1$, $S_2=R^{-1}S_1$, $S_1RS_1=R^{-1}$ and $R^{mh+2}=1$. For $m=1$ the order of $R$ is $h+2$, and $R$ and $S_1$ generate a dihedral group of order $2(h+2)$.
> \item For all vertices $v$,
> \begin{gather}
> \zeta\rho_1(v)=\rho_2(v),\qquad\zeta\rho_2(v)=\rho_1(Rv),\\
> \overline{\rho_1(v)}=\rho_1(S_1v),\qquad\overline{\rho_2(v)}=\rho_2(S_2v).
> \end{gather}
> \item Let the pair $(v,v')$ of vertices be linked. Then the pairs $(wv,wv')$, $w\in W$, the pair $(Rv',v)$ and the pair $(S_1v,S_2v')$ are linked.
> \item The maps $z\mapsto wz$, $w\in W$, $z\mapsto\zeta z$ and $z\mapsto\overline z$ permute the cones $\tau(A,A')$. We have $\zeta\,\tau(A,A')=\tau(RA',A)$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_5_8_a`, proof in `Library/Steps/Viii1step.lean`
- `ClusterFan.Lemma_5_8_b`, proof in `Library/Steps/Fanrs.lean`
- `ClusterFan.Lemma_5_8_c`, proof in `Library/Steps/Rem8.lean`
- `ClusterFan.Theorem_B_d`, proof in `Library/Steps/Fanzeta.lean`
- `ClusterFan.Linked_pairs`, proof in `Library/Steps/Linkone.lean`
- `ClusterFan.Lemma_11_19`, proof in `Library/Steps/Viii11m.lean`

Note: m = 1: part (1) is Lemma_5_8_a, Lemma_5_8_b and Lemma_5_8_c; part (2) is in Theorem_B_d; parts (3) and (4) are Linked_pairs. m >= 2: all four parts are Lemma_11_19.

Reader's comparison of `ClusterFan.Linked_pairs`: **FAITHFUL ON ITS SCOPE**. The scope is m = 1, parts (3) and (4). The print has each m >= 1, and also the parts (1) and (2); other theorems of this entry have them. For m = 1, Definition 5.4 of the fan paper has one more condition (a bracket is 0 if the times differ by h + 1); by a hand check it is always true, and this is not a clause in Lean.

Hypotheses: no published theorem is assumed.

<a id="fan-5-15"></a>
## Remark 5.15 of the fan paper

Printed text (label `rem:JV`):

> In terms of the pairs $(b,y)$, the map $S_2$ fixes the vertices with $b=-\alpha_j$, $j\in I_1$. It maps every other vertex $(b,y)$ to $(c_0b,-y)$; indeed, for $0\le t\le h$, $[(-t-2,i);y]=[(h-t,i^*);-y]$, and the positive root or negative simple root at the time $h-t$ is $c_0\beta(t,i)$. In the same way $S_1$ fixes the vertices with $b=-\alpha_i$, $i\in I_0$, and maps every other vertex $(b,y)$ to $(c_1b,-y)$. For rank at least $2$, Josuat-Verg\`es [26, Section 6] defined automorphisms $S$ and $SR$ of $\CPF(W)$ by products of the reflections of a face, and showed that $R$ and $S$ generate a dihedral group. Let the class $I_0$ be the set that is called $\Pi_\circ$ there; this fixes the choice of the colours. By Section 10.1, the maps $R$, $S$ and $SR$ of [26] are then the maps $R$, $S_1$ and $S_2$ of (5.9). So the group $\langle R,S_1\rangle$ is the dihedral group of [26]. For rank one we have taken $R$ and $S=S_1$ from (5.9).

Status: formal proof.

Lean:

- `ClusterFan.Remark_5_9_a`, proof in `Library/Steps/P7refl.lean`
- `ClusterFan.Remark_5_9_b`, proof in `Library/Steps/Fanjoin.lean`
- `ClusterFan.Remark_5_9_c`, proof in `Library/Steps/Fljoinw.lean`
- `ClusterFan.Remark_5_9_d`, proof in `Library/Steps/P4r61.lean`
- `ClusterFan.Remark_5_9_e`, proof in `Library/Steps/P1c.lean`
- `ClusterFan.Remark_5_9_f`, proof in `Library/Steps/P3p214n.lean`
- `ClusterFan.Remark_5_9_g`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Remark_5_9_h`, proof in `Library/Steps/Rem8.lean`

Note: the sentence that quotes the definitions and the result of Josuat-Verges is compared with that paper, not proved.

Hypotheses: no published theorem is assumed.

<a id="fan-5-16"></a>
## Corollary 5.16 of the fan paper

Printed text (label `cor:real`):

> Let $k\in\Z$. The cones of $\Fan$ that are contained in the real subspace $\zeta^kV$ are the images under $\zeta^k$ of the cones of the Coxeter fan, that is, of the faces of the chambers of $W$ in $V$.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_5_10`, proof in `Library/Steps/Fanreal.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-6-1"></a>
## Theorem 6.1 of the fan paper

Printed text (label `thm:fussfan`):

> Let $W$ be a finite irreducible reflection group of rank $n\ge1$, with either colouring, and let $m\ge2$. There is a complete simplicial fan $\Fan_m$ in $\VC\cong\R^{2n}$ with the following properties.
> \begin{enumerate}
> \item The vectors $\rho_1(v)$ and $\rho_2(v)$, for the vertices $v$ of $\CPF^{(m)}(W)$, span pairwise different rays, and these are the rays of $\Fan_m$.
> \item For $\nu=1$ and for $\nu=2$, and for each set $A$ of vertices of $\CPF^{(m)}(W)$, the vectors $\rho_\nu(v)$, $v\in A$, span a cone of $\Fan_m$ if and only if $A$ is a face of $\CPF^{(m)}(W)$.
> \item $\Fan_m$ is invariant under the maps $z\mapsto wz$, $w\in W$, under $z\mapsto\zeta z$ and under $z\mapsto\overline z$.
> \item Each maximal cone of $\Fan_m$ that contains the point $\sum_{i\in I}\omega_i$ has the rays of all $\omega_i$, $i\in I$, among its rays. Each of its rays is spanned by one of the vectors $\omega_i$, $\zeta\omega_i$ and $\zeta^{-1}\omega_i$, $i\in I$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_11_1`, proof in `Library/Steps/Viii11j.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-6-2"></a>
## Lemma 6.2 of the fan paper

Printed text (label `lem:mGK`):

> Let $(A,A')$ be a linked pair of facets over $C$ and $D$ with the vectors $y_a$ and $y'_b$. Then $y'_b=\sum_aG_{ab}y_a$ for each lift $b$ of $D$, where $a$ runs over the lifts of $C$ with $0\le t_b-t_a\le L-1$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_7`, proof in `Library/Steps/Viii11m.lean`

Note: part (2) of the earlier lemma.

Hypotheses: no published theorem is assumed.

<a id="fan-6-3"></a>
## Theorem 6.3 of the fan paper

Printed text (label `thm:msign`):

> Let $m\ge2$, and let $(A,A')$ be a linked pair of facets of $\CPF^{(m)}(W)$. The determinant
> \[
> \det\Bigl(\sin\bigl((m(E_{ab}-1)+1)\varphi\bigr)\,G_{ab}\Bigr),\qquad\varphi=\frac\pi{mh+2},
> \]
> is not zero and has the sign of $\det(G_{ab})$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_11_16`, proof in `Library/Steps/Viii11m.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-6-4"></a>
## Corollary 6.4 of the fan paper

Printed text (label `cor:mdet`):

> Let $(A,A')$ be a linked pair of facets. The $2n$ vectors $\rho_1(v)$, $v\in A$, and $\rho_2(v')$, $v'\in A'$, form a basis of the real vector space $\VC$. For a fixed facet $A$, a fixed orientation of $\VC$ and a fixed order of the vertices of $A$, the sign of their determinant is the sign of $\det(G_{ab})$ up to a sign that does not depend on $A'$.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_11_17`, proof in `Library/Steps/Viii11m.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-6-5"></a>
## Lemma 6.5 of the fan paper

Printed text (label `lem:mnext`):

> Let $N$ be a set of $n-1$ pairwise compatible $m$-labels, and let the complements of $N$ be those of Lemma \textup{2.8}. For each complement $b$, at the time $T$, there are a complement $b_1$ at a time $T_1$ with $T+2\le T_1\le T+h$ and numbers $c_e\ge0$ with
> \begin{equation}
> d_{b_1}=-d_b+\sum_{e\in N,\,T<t_e<T_1}c_ed_e .
> \end{equation}
> We have $\bk b{b_1}=-1$. The map $b\mapsto b_1$ is a bijection of the set of all complements.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_20`, proof in `Library/Steps/Viii11c.lean`
- `ClusterFan.Exchange_lemma`, proof in `Library/Steps/Fanexch.lean`

Note: the coefficients 1 and c_e >= 0: Exchange_lemma.

Reader's comparison of `ClusterFan.Exchange_lemma`: **STRONGER**. 6.5 is `ClusterFan.Exchange_lemma` without the clause on [T, T_1].

Hypotheses: no published theorem is assumed.

<a id="fan-6-6"></a>
## Lemma 6.6 of the fan paper

Printed text (label `lem:mrow`):

> Let $(A,A')$ be a linked pair of facets over $C$ and $D$, and let $b\in D$. The numbers $K_{ba}$, $a\in C$, are all $\ge0$ or all $\le0$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_21`, proof in `Library/Steps/Viii11m.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-6-7"></a>
## Proposition 6.7 of the fan paper

Printed text (label `prop:mwalls`):

> Let $B$ be the set of $2n-1$ vertices of the two copies that belongs to a wall of a cone $\tau(A,A')$. There are exactly two maximal cones whose sets of vertices contain $B$. They lie on opposite sides of the hyperplane that the wall spans.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_11_22`, proof in `Library/Steps/Viii11c.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-7-1"></a>
## Lemma 7.1 of the fan paper

Printed text (label `lem:fixfan`):

> Let $\Sigma$ be a complete simplicial fan in a real vector space $U$, with a chosen vector $\rho(v)$ on each ray $v$. Let $\Theta$ be a finite group of linear maps of $U$ that permutes the vectors $\rho(v)$ and the cones of $\Sigma$. For an atom $O$ put $\rho(O)=\sum_{v\in O}\rho(v)$. The cones spanned by the vectors $\rho(O)$, $O\in A$, for the faces $A$ of $\Orb_\Theta(\Sigma)$, form a complete simplicial fan in the space $U^\Theta$ of the fixed points of $\Theta$, and different faces $A$ give different cones.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_6_1`, proof in `Library/Steps/Fanfix.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-7-2"></a>
## Proposition 7.2 of the fan paper

Printed text (label `prop:induced`):

> Let $Y$ be a flat, and let $\Theta$ be a finite group of maps (7.2) such that $wY=Y$ for the elements $w$ in these maps. Let $\Theta_1$ and $\Theta_2$ be the groups of automorphisms of $\CPF(W)_Y$ that $\Theta$ induces on the two copies. Put
> \[
> U=\{z\in Y\oplus\ii Y:\theta(z)=z\text{ for all }\theta\in\Theta\},\qquad d=\dim_\R U .
> \]
> There is a complete simplicial fan in $U$ whose set of rays is a disjoint union $P_1\sqcup P_2$ such that the subcomplex induced on $P_\nu$ is isomorphic to $\Orb_{\Theta_\nu}(\CPF(W)_Y)$, for $\nu=1,2$. The vectors on the rays in $P_\nu$ are the sums $\sum_{v\in O}\rho_\nu(v)$ over the atoms $O$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_6_2`, proof in `Library/Steps/Fangapa.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-7-3"></a>
## Theorem 7.3 of the fan paper

Printed text (label `thm:refl`):

> Let $w\in W$, let $Y$ be a flat with $wY=Y$, and put $d=\dim\bigl(Y\cap\ker(w^2-1)\bigr)$ and $U=\bigl(Y\cap\ker(w-1)\bigr)\oplus\ii\bigl(Y\cap\ker(w+1)\bigr)\subset\VC$. For $\nu=1,2$ let $K_\nu=\Orb_{S_\nu\circ w}(\CPF(W)_Y)$.
> \begin{enumerate}
> \item The real space $U$ has the dimension $d$. There is a complete simplicial fan in $U$ whose set of rays is a disjoint union $P_1\sqcup P_2$ such that $K_\nu$ is isomorphic to the subcomplex induced on $P_\nu$ for $\nu=1,2$.
> \item $\Ht_i(K_1;\Z)\cong\Ht^{d-2-i}(K_2;\Z)$ for all $i$, and $\widetilde\chi(K_1)=(-1)^{\dim Y}\widetilde\chi(K_2)$ for the reduced Euler characteristics.
> \item The elements $u\in W$ with $uw=wu$ and $uY=Y$ act on $U$ by $z\mapsto uz$. These maps are orthogonal, and they keep the fan and the sets $P_1$ and $P_2$. On $K_1$ and on $K_2$ let $u$ act by the map that $[x;y]\mapsto[x;uy]$ induces on the orbits. Let $u$ act on cohomology by $(u^{-1})^*$. Then the isomorphism in \textup{(2)} can be chosen such that it commutes with the action of each such $u$ up to the factor $\det\bigl(u|_{Y\cap\ker(w^2-1)}\bigr)$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_6_3_a`, proof in `Library/Steps/Fanind.lean`
- `ClusterFan.Theorem_6_3_b`, proof in `Library/Steps/Join68.lean`
- `ClusterFan.Theorem_6_3_c`, proof in `Library/Steps/Faneqk.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-7-4"></a>
## Corollary 7.4 of the fan paper

Printed text (label `cor:spheres`):

> Let $w\in W$. Each of the complexes $\Orb_{S_1\circ w}(\CPF(W))$ and $\Orb_{S_2\circ w}(\CPF(W))$ is homotopy equivalent to a wedge of spheres of one dimension, and the number of spheres is the same for both. Here the complex $\{\emptyset\}$ counts as one sphere $S^{-1}$.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_6_4_a`, proof in `Library/Steps/Fanwedge.lean`
- `ClusterFan.Corollary_6_4_b`, proof in `Library/Steps/Fanrest.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-7-5"></a>
## Example 7.5 of the fan paper

Printed text (label `ex:w1`):

> Let $w=1$. The fixed space of $z\mapsto\overline z$ is $V$. By Corollary 5.16 the cones of $\Fan$ in $V$ form the Coxeter fan, and they cover $V$; so this is the fixed fan. The rays of the Coxeter fan are spanned by the vectors $g\omega_i$, $g\in W$, $i\in I$. Those with $i\in I_0$ are rays of the first copy, because $\rho_1([(0,i);g\omega_i])=g\omega_i$. Those with $i\in I_1$ are rays of the second copy, because $\rho_2([(-1,i);g\omega_i])=g\omega_i$. So $\Orb_{S_1}(\CPF(W))$ and $\Orb_{S_2}(\CPF(W))$ are the type-selected subcomplexes of the Coxeter complex of the types $I_0$ and $I_1$. For $n\ge2$ the reduced Euler characteristics of both complexes are, up to sign, the Springer number of $W$, by [26, Proposition 8.9]. So for $w=1$ and $n\ge2$ the equality of the two numbers in Corollary 7.4 was known.

Status: formal proof.

Lean:

- `ClusterFan.Example_6_5`, proof in `Library/Steps/Fanjoin.lean`

Note: the comparison with the Springer number and with earlier work quotes the literature and has no Lean theorem.

Hypotheses: no published theorem is assumed.

<a id="fan-7-6"></a>
## Lemma 7.6 of the fan paper

Printed text (label `lem:balanced`):

> Let $\Delta$ be the complex of a complete simplicial fan in a real space of dimension $d$. Let its vertex set be the disjoint union of $P_1$ and $P_2$, and let $\Delta_\nu$ be the subcomplex induced on $P_\nu$. Let $n_1$ and $n_2$ be integers with $n_1+n_2\le d$ such that each face of $\Delta_\nu$ has at most $n_\nu$ vertices, for $\nu=1,2$. Then $n_1+n_2=d$, and $\Delta_\nu$ is pure of dimension $n_\nu-1$ and Cohen-Macaulay over $\Z$ for $\nu=1,2$. Moreover, for $\nu=1,2$ and each face $A$ of $\Delta_\nu$ with $m$ vertices, $\lk_{\Delta_\nu}A$ is homotopy equivalent to a wedge of $|\widetilde\chi(\lk_{\Delta_\nu}A)|$ spheres of dimension $n_\nu-m-1$. In particular $\Delta_\nu$ is homotopy Cohen-Macaulay.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_6_6_a`, proof in `Library/Steps/Reflx.lean`
- `ClusterFan.Lemma_6_6_b`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Lemma_6_6_c`, proof in `Library/Steps/Rothty.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-7-7"></a>
## Lemma 7.7 of the fan paper

Printed text (label `lem:diagram`):

> Let $W$ and $W'$ be finite irreducible reflection groups on $V$ and $V'$, each with a colouring, and let a prime mark the objects of $W'$. Let $\delta\colon V\to V'$ be an isometry with $\delta\alpha_i=\alpha'_{\delta(i)}$ for a bijection $\delta\colon I\to I'$. Let $e\in\{0,1\}$ be such that $\delta(I_t)=I'_{t+e}$ for all $t$. Then $h'=h$. For a place $x=(t,i)$ of $W$ put $x^\delta=(t+e,\delta(i))$.
> \begin{enumerate}
> \item The map $[x;y]\mapsto[x^\delta;\delta y]$ is an isomorphism from $\CPF(W)$ onto $\CPF(W')$, and $\rho'_\nu([x^\delta;\delta y])=\zeta^e\delta\rho_\nu([x;y])$ for $\nu=1,2$.
> \item Let $W'=W$, with the same simple roots and the same colouring. Then the map $z\mapsto\zeta^e\delta z$ keeps $\Fan$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_6_7`, proof in `Library/Steps/Reflx.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-7-8"></a>
## Theorem 7.8 of the fan paper

Printed text (label `thm:cmrefl`):

> Let $W$ be a finite irreducible reflection group on $V$, let $g$ be an isometry of $V$ with $gWg^{-1}=W$, and let $j$ be an integer with $j\equiv e(g)\pmod2$. Put
> \[
> Tz=\zeta^jg\overline z\quad(z\in\VC),\qquad U=\{z\in\VC:\ Tz=z\},\qquad d=\dim_\R U .
> \]
> \begin{enumerate}
> \item For $\nu=1,2$ there is an automorphism $T_\nu$ of $\CPF(W)$ with $T\rho_\nu(v)=\rho_\nu(T_\nu v)$ for all vertices $v$.
> \item For a cone of $\Fan$ that $T$ maps onto itself, the sums of the vectors $\rho_\nu(v)$ over the orbits of $T$ on its rays span a simplicial cone in $U$. These cones form a complete simplicial fan $\Sigma_T$ in $U$, and $d=\dim\ker(g^2-1)$.
> \item All maximal cones of $\Sigma_T$ have the same number $n_1$ of rays that come from the first copy, and the same number $n_2$ of rays that come from the second copy.
> \item We have $n_1+n_2=d$. For $\nu=1,2$ the complex $K_\nu=\Orb_{T_\nu}(\CPF(W))$ is pure of dimension $n_\nu-1$ and homotopy Cohen-Macaulay. In particular it is Cohen-Macaulay over $\Z$. For each face $A$ of $K_\nu$ with $m$ vertices, the empty face included, $\lk_{K_\nu}A$ is homotopy equivalent to a wedge of $|\widetilde\chi(\lk_{K_\nu}A)|$ spheres of dimension $n_\nu-m-1$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_6_8`, proof in `Library/Steps/Fangapa.lean`
- `ClusterFan.Isometries_homotopy`, proof in `Library/Steps/Reflhcm.lean`

Note: part (4) with the homotopy Cohen-Macaulay property and the wedges for the links: Isometries_homotopy.

Hypotheses: no published theorem is assumed.

<a id="fan-7-9"></a>
## Lemma 7.9 of the fan paper

Printed text (label `lem:exchange`):

> Let $F\cup A$ and $F\cup A'$ be faces of $\Fan$ such that $A$ is in the first copy and $A'$ is in the second copy. Then there is $w\in W$ that fixes each vertex of $F$ such that $F\cup wA\cup A'$ is a face of $\Fan$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_6_9`, proof in `Library/Steps/Reflx.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-7-10"></a>
## Corollary 7.10 of the fan paper

Printed text (label `cor:cmrefl`):

> Let $w\in W$, and let $F$ be a reflection of the dihedral group $\langle R,S_1\rangle$. Then $\Orb_{F\circ w}(\CPF(W))$ is pure and homotopy Cohen-Macaulay, and in particular Cohen-Macaulay over $\Z$. The link of each of its faces, the empty face included, is homotopy equivalent to a wedge of spheres of the dimension of the link. The sum of the dimensions of the two complexes $\Orb_{S_1\circ w}(\CPF(W))$ and $\Orb_{S_2\circ w}(\CPF(W))$ is $\dim\ker(w^2-1)-2$.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_6_10_a`, proof in `Library/Steps/Reflx.lean`
- `ClusterFan.Corollary_6_10_b`, proof in `Library/Steps/Fanjoin.lean`
- `ClusterFan.Corollary_6_10_c`, proof in `Library/Steps/Fandih.lean`
- `ClusterFan.Dihedral_homotopy`, proof in `Library/Steps/Reflhcm.lean`
- `ClusterFan.Reflections_homotopy`, proof in `Library/Steps/Reflhcm.lean`

Note: the homotopy Cohen-Macaulay property and the wedges for the links: Dihedral_homotopy; with the sum of the dimensions: Reflections_homotopy.

Hypotheses: no published theorem is assumed.

<a id="fan-7-11"></a>
## Example 7.11 of the fan paper (a flat)

Printed text (label `ex:flat`):

> Let $W$ be of type $A_3$. It acts on $V=\{z\in\R^4:\sum_iz_i=0\}$ by the permutations of the coordinates. Let $I_0$ consist of the two end nodes, let $w=1$, and let $Y$ be the plane $z_1=z_2$ in $V$. For a non-empty proper subset $B$ of $\{1,2,3,4\}$ let $e_B$ be the orthogonal projection of $\sum_{i\in B}e_i$ onto $V$, where $e_1,\dots,e_4$ is the standard basis. The vectors $e_B$ span the rays of the Coxeter fan. A set of them spans a cone if and only if the sets $B$ form a chain. By Example 7.5, $e_B$ belongs to the first copy if $|B|$ is $1$ or $3$, and to the second copy if $|B|=2$. By the same example, the faces of $\Fan$ that complex conjugation keeps are the faces of the Coxeter fan, and conjugation fixes each of their vertices. So the cones of the fan of Proposition 7.2 in $Y$ are the cones of the Coxeter fan that are contained in $Y$. The plane $Y$ contains $e_B$ for exactly the six sets
> \[
> \{3\},\ \{3,4\},\ \{4\},\ \{1,2,4\},\ \{1,2\},\ \{1,2,3\} .
> \]
> So this fan has six rays and six maximal cones. In the cyclic order above each set and the next one form a chain, so these six pairs span the maximal cones. So $\Orb_{S_1}(\CPF(W)_Y)$ has four vertices and the two edges $\{e_{\{3\}},e_{\{1,2,3\}}\}$ and $\{e_{\{4\}},e_{\{1,2,4\}}\}$. It is not connected, so it is not Cohen-Macaulay over $\Z$. The cone spanned by $e_{\{3\}}$ and $e_{\{1,2,3\}}$ has two rays in the first copy, and the cone spanned by $e_{\{1,2\}}$ and $e_{\{1,2,3\}}$ has only one. With the other colouring, $\Orb_{S_2}(\CPF(W)_Y)$ consists of two disjoint edges.

Status: formal proof.

Lean:

- `ClusterFan.Example_6_11_a`, proof in `Library/Steps/Reflx.lean`
- `ClusterFan.Example_6_11_b`, proof in `Library/Steps/Fangapa.lean`
- `ClusterFan.Example_6_11_c`, proof in `Library/Steps/Fangapa.lean`
- `ClusterFan.Example_6_11_d`, proof in `Library/Steps/Sxflat.lean`
- `ClusterFan.Example_6_11_e`, proof in `Library/Steps/Fangapa.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-7-12"></a>
## Lemma 7.12 of the fan paper

Printed text (label `lem:pl`):

> \begin{enumerate}
> \item The complex of a complete simplicial fan in a real space of dimension $d$ is a combinatorial sphere of dimension $d-1$.
> \item Let $\Sigma$, $U$ and $\Theta$ be as in Lemma \textup{7.1}. Then $\Orb_\Theta(\Sigma)$ is a combinatorial sphere of dimension $\dim U^\Theta-1$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_6_12_a`, proof in `Library/Steps/Plsph.lean`
- `ClusterFan.Lemma_6_12_b`, proof in `Library/Steps/Plsphw.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-7-13"></a>
## Corollary 7.13 of the fan paper

Printed text (label `cor:pl`):

> \begin{enumerate}
> \item The complex of $\Fan(W)$ is a combinatorial sphere of dimension $2n-1$.
> \item Let $w\in W$ and $d=\dim\ker(w^2-1)$. There is a combinatorial sphere of dimension $d-1$ whose vertex set is a disjoint union $P_1\sqcup P_2$ such that, for $\nu=1,2$, the subcomplex induced on $P_\nu$ is isomorphic to $\Orb_{S_\nu\circ w}(\CPF(W))$.
> \item Let $W_1,\dots,W_r$ be finite irreducible reflection groups, each with a colouring, and let $n$ be the sum of their ranks. The cones $\sigma_1\times\dots\times\sigma_r$ with $\sigma_k\in\Fan(W_k)$ form a complete simplicial fan in a real space of dimension $2n$. Its complex is the join of the complexes of the fans $\Fan(W_k)$, and it is a combinatorial sphere of dimension $2n-1$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Corollary_6_13_a`, proof in `Library/Steps/Plsphw.lean`
- `ClusterFan.Corollary_6_13_b`, proof in `Library/Steps/Plsphw.lean`
- `ClusterFan.Corollary_6_13_c`, proof in `Library/Steps/Plsphw.lean`
- `ClusterFan.Corollary_6_13_d`, proof in `Library/Steps/Plsphw.lean`
- `ClusterFan.Corollary_6_13_e`, proof in `Library/Steps/Plsphw.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-8-1"></a>
## Theorem 8.1 of the fan paper (homology and traces)

Printed text (label `thm:rot`):

> Let $m\ge1$, let $Y$ be a flat, and let $H$ be a set of pairs $(j,w)$ with $j\in\Z$, $w\in W$ and $wY=Y$. Let $\Theta_H$ be the group of automorphisms of $\CPF^{(m)}(W)_Y$ generated by the $R^j\circ w$, $(j,w)\in H$. Let
> \[
> E=\bigl\{z\in Y\otimes\C:\ wz=e^{-2\pi\ii j/(mh+2)}z\ \text{ for all }(j,w)\in H\bigr\},\qquad s=\dim_\C E ,
> \]
> and let $K=\Orb_{\Theta_H}(\CPF^{(m)}(W)_Y)$.
> \begin{enumerate}
> \item $K$ is pure of dimension $s-1$ and homotopy Cohen-Macaulay. In particular it is Cohen-Macaulay over $\Z$.
> \item $\Ht_{s-1}(K;\Z)$ is a free abelian group of rank $(mh+1)^s$, and $\Ht_i(K;\Z)=0$ for all $i\neq s-1$. So $\widetilde\chi(K)=-(-mh-1)^s$. The complex $K$ is homotopy equivalent to a wedge of $(mh+1)^s$ spheres of dimension $s-1$.
> \item Let $g=R^k\circ u$ with $k\in\Z$, $u\in W$ and $uY=Y$. Suppose that for each $(j,w)\in H$ there is $(j',w')\in H$ with $(R^j\circ w)\circ g=g\circ(R^{j'}\circ w')$ on the vertices of $\CPF^{(m)}(W)_Y$. Then $g$ permutes the vertices of $K$ and induces a map on $\Ht_{s-1}(K;\Z)$, and the trace of this map is
> \[
> (-1)^s(-mh-1)^d,\qquad d=\dim_\C\bigl\{z\in E:\ uz=e^{-2\pi\ii k/(mh+2)}z\bigr\} .
> \]
> The trace of the induced map on $\Ht_{s-1}(K;\Q)$ is the same number.
> \item Let $Y=V$. There is a pair $(j,w)\in\Z\times W$, which need not be in $H$, with the following properties: $K=\Orb_{R^j\circ w}(\CPF^{(m)}(W))$; $E=\ker\bigl(w-e^{-2\pi\ii j/(mh+2)}\bigr)$; and a face $\tau$ of $\CPF^{(m)}(W)$ satisfies $(R^{j'}\circ w')(\tau)=\tau$ for all $(j',w')\in H$ if and only if $(R^j\circ w)(\tau)=\tau$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_7_1_a`, proof in `Library/Steps/Rothty.lean`
- `ClusterFan.Theorem_7_1_b`, proof in `Library/Steps/Fangapb.lean`
- `ClusterFan.Theorem_11_26_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Theorem_11_26_b`, proof in `Library/Steps/Rotlev.lean`
- `ClusterFan.Theorem_11_26_c`, proof in `Library/Steps/Fusslem.lean`
- `ClusterFan.Theorem_11_26_d`, proof in `Library/Steps/Rothty.lean`
- `ClusterFan.Trace_over_flat`, proof in `Library/Steps/Fanmtr.lean`

Note: m = 1: Theorem_7_1_a and Theorem_7_1_b, and Trace_over_flat for (3) with the assumption only over the flat; m >= 2: Theorem_11_26_a, Theorem_11_26_b, Theorem_11_26_c and Theorem_11_26_d.

Reader's comparison of `ClusterFan.Trace_over_flat`: **SAME**. The assumption on g is only on the vertices over Y, in the printed direction. Same eigenvalue exp(-2 pi i k/(h+2)), trace over Z and over Q, g permutes the vertices of K. Parts (1), (2), (4) and m >= 2 are not in this Lean theorem.

Hypotheses: no published theorem is assumed.

<a id="fan-8-2"></a>
## Corollary 8.2 of the fan paper

Printed text (label `cor:dihedral`):

> Let $W$ be a finite irreducible reflection group, $F\in\langle R,S_1\rangle$ and $w\in W$. Then $\Orb_{F\circ w}(\CPF(W))$ is pure and homotopy Cohen-Macaulay, and in particular Cohen-Macaulay over $\Z$. The link of each of its faces, the empty face included, is homotopy equivalent to a wedge of spheres of the dimension of the link. Its face poset is the poset of the faces $\tau$ of $\CPF(W)$ with $(F\circ w)(\tau)=\tau$.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_7_2_a`, proof in `Library/Steps/Fandih.lean`
- `ClusterFan.Corollary_7_2_b`, proof in `Library/Steps/Fanelem.lean`
- `ClusterFan.Dihedral_homotopy`, proof in `Library/Steps/Reflhcm.lean`

Note: the homotopy Cohen-Macaulay property and the wedges for the links: Dihedral_homotopy.

Hypotheses: no published theorem is assumed.

<a id="fan-8-3"></a>
## Corollary 8.3 of the fan paper

Printed text (label `cor:fussfan`):

> Let $m\ge2$, let $Y$ be a flat, and let $\CPF^{(m)}(W)_Y$ be the subcomplex of the faces of $\CPF^{(m)}(W)$ all of whose vertices $(a,y)$ have $y\in Y$.
> \begin{enumerate}
> \item Let $H$ be a set of pairs $(j,w)$ with $j\in\Z$, $w\in W$ and $wY=Y$, and let $\Theta_H$ be the group of automorphisms of $\CPF^{(m)}(W)_Y$ generated by the $R^j\circ w$, $(j,w)\in H$. Let
> \[
> s=\dim_\C\bigl\{z\in Y\otimes\C:\ wz=e^{-2\pi\ii j/(mh+2)}z\ \text{ for all }(j,w)\in H\bigr\} .
> \]
> Then $\Orb_{\Theta_H}(\CPF^{(m)}(W)_Y)$ is pure of dimension $s-1$ and homotopy Cohen-Macaulay. In particular it is Cohen-Macaulay over $\Z$.
> \item Let $w\in W$ with $wY=Y$, let $d=\dim(Y\cap\ker(w^2-1))$, and let $K_\nu=\Orb_{S_\nu\circ w}(\CPF^{(m)}(W)_Y)$ for $\nu=1,2$. Then $\Ht_i(K_1;\Z)\cong\Ht^{d-2-i}(K_2;\Z)$ for all $i$.
> \item Let $m$ be even, and let $w$, $K_1$ and $K_2$ be as in part \textup{(2)}. Then $K_1$ and $K_2$ are pure and homotopy Cohen-Macaulay, and in particular Cohen-Macaulay over $\Z$. The link of each of their faces, the empty face included, is homotopy equivalent to a wedge of spheres of the dimension of the link. Moreover
> \[
> \dim K_1=\dim\bigl(Y\cap\ker(w-1)\bigr)-1,\qquad\dim K_2=\dim\bigl(Y\cap\ker(w+1)\bigr)-1 .
> \]
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Corollary_11_2_a`, proof in `Library/Steps/Viii11j.lean`
- `ClusterFan.Corollary_11_2_b`, proof in `Library/Steps/Fcjoinc.lean`
- `ClusterFan.Corollary_11_2_c`, proof in `Library/Steps/Fcjoinc.lean`
- `ClusterFan.Corollary_11_2_d`, proof in `Library/Steps/Flevm.lean`
- `ClusterFan.Corollary_11_2_e`, proof in `Library/Steps/Fussfan.lean`
- `ClusterFan.Corollary_11_2_f`, proof in `Library/Steps/Rothty.lean`
- `ClusterFan.Corollary_11_2_g`, proof in `Library/Steps/A3easy.lean`
- `ClusterFan.Even_levels_homotopy`, proof in `Library/Steps/Reflhcm.lean`

Note: part (3), for even m, with the homotopy Cohen-Macaulay property and the wedges for the links: Even_levels_homotopy. For odd m >= 3 neither the corollary nor Lean claims this for the reflections.

Hypotheses: no published theorem is assumed.

<a id="fan-8-4"></a>
## Lemma 8.4 of the fan paper

Printed text (label `lem:onemap`):

> Let $m\ge1$, and let $Y$ and $H$ be as above. There is a pair $q\in\Z\times W$ with the following two properties: $\ker(A_q-1)=E_Y(H)$, and $\theta_q$ keeps a face $\tau$ of $\CPF^{(m)}(W)$ if and only if $\tau$ is a $\Theta_H$-invariant face of $\CPF^{(m)}(W)_Y$. In particular $K_Y(H)=\Orb_{\theta_q}(\CPF^{(m)}(W))$. For $Y=V$ this says that $E(H)=\ker(A_q-1)$, that $H$ keeps a face if and only if $\theta_q$ keeps it, and that $K(H)=\Orb_{\theta_q}(\CPF^{(m)}(W))$.

Status: formal proof.

Lean:

- `ClusterFan.One_rotation`, proof in `Library/Steps/Onemapone.lean`
- `ClusterFan.Lemma_7_4`, proof in `Library/Steps/Fangapb.lean`
- `ClusterFan.Lemma_11_29`, proof in `Library/Steps/Fusslem.lean`

Note: m = 1, each flat Y, on the complex CPF(W) itself: One_rotation; its second part is the last sentence, for Y = V. Lemma_11_29 is for all m >= 1 and each flat, in the coordinates of CPF^(m)(W). Lemma_7_4 is the case m = 1 and Y = V.

Reader's comparison of `ClusterFan.One_rotation`: **FAITHFUL ON ITS SCOPE**. The scope is m = 1, on CPF(W) itself. The print has each m >= 1; Lemma_11_29 has it, and the reader did not read that theorem.

Hypotheses: no published theorem is assumed.

<a id="fan-8-5"></a>
## Lemma 8.5 of the fan paper

Printed text (label `lem:hopf`):

> Let $T$ be an automorphism of a finite simplicial complex $\Delta$. Then
> \[
> \sum_{i\ge-1}(-1)^i\tr\bigl(T\mid\Ht_i(\Delta;\Q)\bigr)=\widetilde\chi\bigl(\Orb_T(\Delta)\bigr) .
> \]

Status: formal proof.

Lean:

- `ClusterFan.Lemma_7_5_a`, proof in `Library/Steps/P6l25.lean`
- `ClusterFan.Lemma_7_5_b`, proof in `Library/Steps/P6l25.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-8-6"></a>
## Theorem 8.6 of the fan paper

Printed text (label `thm:trace-cpf`):

> Let $k\in\Z$ and $w\in W$, and let $\mu$ be a root of unity of the order $(h+2)/\gcd(h+2,k)$. Then
> \[
> \tr\bigl(R^k\circ w\mid\Ht_{n-1}(\CPF(W);\Q)\bigr)=(-1)^n(-h-1)^{\dim_\C\ker(w-\mu)} .
> \]

Status: formal proof.

Lean:

- `ClusterFan.Theorem_7_6_a`, proof in `Library/Steps/Vi1step.lean`
- `ClusterFan.Theorem_7_6_b`, proof in `Library/Steps/Conj86full.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-8-7"></a>
## Theorem 8.7 of the fan paper

Printed text (label `thm:twrot`):

> Let $m\ge1$, let $\delta$ be as above, $k\in\Z$ and $w\in W$, and let $T=R^k\circ w\circ\delta$ on $\CPF^{(m)}(W)$. Let $s$ be the dimension of the eigenspace of $w\delta$ in $\VC$ for the eigenvalue $e^{-2\pi\ii k/(mh+2)}$, and let $K=\Orb_T(\CPF^{(m)}(W))$.
> \begin{enumerate}
> \item $K$ is pure of dimension $s-1$ and Cohen-Macaulay over $\Z$. The group $\Ht_{s-1}(K;\Z)$ is free of rank $(mh+1)^s$, and $\Ht_i(K;\Z)=0$ for all $i\ne s-1$. Moreover $\widetilde\chi(K)=-(-mh-1)^s$.
> \item $\tr\bigl(T\mid\Ht_{n-1}(\CPF^{(m)}(W);\Q)\bigr)=(-1)^n(-mh-1)^s$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_7_14_a`, proof in `Library/Steps/Twrot.lean`
- `ClusterFan.Theorem_7_14_b`, proof in `Library/Steps/Twrot.lean`
- `ClusterFan.Twisted_rotations_m`, proof in `Library/Steps/Twlev.lean`
- `ClusterFan.Twisted_trace_m`, proof in `Library/Steps/Twlev.lean`

Note: m = 1: Theorem_7_14_a and Theorem_7_14_b; m >= 2: Twisted_rotations_m and Twisted_trace_m.

Reader's comparison of `ClusterFan.Twisted_rotations_m`: **SAME**. Convention: the Lean rotation for m >= 2 is the inverse of the printed R (it raises the colour; the printed R is x -> x[-1]), and the Lean eigenvalue is exp(+2 pi i k/(mh+2)). The two changes cancel. Lean has k >= 0; as R^(mh+2) = 1 (printed Lemma 5.14), this covers all integers k. m = 1 is not in this Lean theorem.

Reader's comparison of `ClusterFan.Twisted_trace_m`: **STRONGER**. The printed rational trace; Lean adds the trace over Z. Same convention as `ClusterFan.Twisted_rotations_m`. m = 1 is not in this Lean theorem.

Hypotheses: no published theorem is assumed.

<a id="fan-8-8"></a>
## Lemma 8.8 of the fan paper

Printed text (label `lem:twpark`):

> Let $w\in W$ and $a\in\Z$. The number of the elements of $\mathrm{Park}_c(M)$ that $w\delta\kappa^a$ fixes is $(Mh+1)^e$ with $e=\dim_\C\ker\bigl(w\delta-e^{2\pi\ii a/(Mh)}\bigr)$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_7_15`, proof in `Library/Steps/Twrot.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-8-9"></a>
## Proposition 8.9 of the fan paper

Printed text (label `prop:fh-count`):

> Let $m\ge1$, $k\in\Z$ and $w\in W$, and let $T=R^k\circ w\circ\delta$ on $\CPF^{(m)}(W)$. Then
> \[
> \widetilde\chi\bigl(\Orb_T(\CPF^{(m)}(W))\bigr)=-(-mh-1)^s,\qquad s=\dim_\C\ker\bigl(w\delta-e^{-2\pi\ii k/(mh+2)}\bigr) .
> \]

Status: formal proof.

Lean:

- `ClusterFan.Theorem_7_14_a`, proof in `Library/Steps/Twrot.lean`
- `ClusterFan.Theorem_7_14_b`, proof in `Library/Steps/Twrot.lean`
- `ClusterFan.Proposition_11_30_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Proposition_11_30_b`, proof in `Library/Steps/Rotlev.lean`
- `ClusterFan.Proposition_11_30_c`, proof in `Library/Steps/Fusslem.lean`
- `ClusterFan.Twisted_rotations_m`, proof in `Library/Steps/Twlev.lean`

Note: m = 1: Theorem_7_14_a and Theorem_7_14_b; m >= 2: Twisted_rotations_m; Proposition_11_30_a, Proposition_11_30_b and Proposition_11_30_c is the case delta = 1.

Reader's comparison of `ClusterFan.Twisted_rotations_m`: **STRONGER**. The Euler characteristic is one clause of `ClusterFan.Twisted_rotations_m`.

Hypotheses: no published theorem is assumed.

<a id="fan-8-10"></a>
## Example 8.10 of the fan paper

Printed text:

> Let $n=1$ and $I=I_0$, so $h=2$ and $L=2m+2$. By (5.1), $\rho_1$ maps the vertices of $K=\CPF^{(m)}(W)$ to the $2m+2$ points $\zeta^{2i}\omega_1$, $0\le i\le2m+1$. The map $R$ is the multiplication by $\zeta^2$, so it permutes these points cyclically. The trace of $R^k$ on $\Ht_0(K;\Z)$ is the number of the fixed points minus $1$. So it is $-1$ if $2m+2$ does not divide $k$. This is the formula above for $u=1$, because $\ker(1-\mu_k)=0$. For $u=-1$ and $k=m+1$ we have $\mu_k=-1$. So $R^k\circ u$ is the identity, and the trace is $2m+1$.

Status: formal proof.

Lean:

- `ClusterFan.Example_11_28_a`, proof in `Library/Steps/Fanone.lean`
- `ClusterFan.Example_11_28_b`, proof in `Library/Steps/Rem8.lean`
- `ClusterFan.Example_11_28_c`, proof in `Library/Steps/Fangapbx.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-8-11"></a>
## Lemma 8.11 of the fan paper

Printed text (label `lem:fh-len`):

> \begin{enumerate}
> \item Let $x$ be a product of $r$ reflections with the roots $b_1,\dots,b_r$. Then $\ell(x)\le r$. If $\ell(x)=r$, then $b_1,\dots,b_r$ is a basis of the orthogonal complement of $\Fix(x)$.
> \item Each $x\in W$ is a product of $\ell(x)$ reflections.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_31`, proof in `Library/Steps/Fusslem.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-8-12"></a>
## Lemma 8.12 of the fan paper

Printed text (label `lem:fh-faces`):

> \begin{enumerate}
> \item Let $a$ and $b$ be places with $s_bs_a\preceq\gamma$ and $\ell(s_bs_a)=2$. Then $\bk ab=0$.
> \item A set $B$ of $m$-labels is pairwise compatible if and only if $\mathsf q_s(B)\preceq\gamma$ and $\ell(\mathsf q_s(B))=|B|$.
> \item Let $B$ be pairwise compatible, and let $s\le t\le s+L$. For the lifts $a$ of $B$ in $[s,s+L-1]$,
> \[
> \varpi(B_{t-1})\cdots\varpi(B_s)\,l_a=\begin{cases}\gamma l_a&\text{if }t_a<t,\\l_a&\text{if }t_a\ge t.\end{cases}
> \]
> The vectors $l_a$ for these lifts form a basis of $\Fix\bigl(\mathsf q_s(B)^{-1}\gamma\bigr)$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_32`, proof in `Library/Steps/Fusslem.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-8-13"></a>
## Lemma 8.13 of the fan paper

Printed text (label `lem:fh-fact`):

> Let $v\in W$ and $v\preceq\gamma$. There is exactly one family of sets $M_t\subset\mathcal T_t$, $1\le t\le h$, with $v=\varpi(M_1)\varpi(M_2)\cdots\varpi(M_h)$ and $\ell(v)=\sum_t|M_t|$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_33`, proof in `Library/Steps/Fusslem.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-8-14"></a>
## Theorem 8.14 of the fan paper

Printed text (label `thm:fh-park`):

> Let $w\in W$ and $a\in\Z$. The number of the elements of $\mathrm{Park}_c(M)$ that $w\kappa^a$ fixes is $(Mh+1)^\delta$ with $\delta=\dim_\C\ker\bigl(w-e^{2\pi\ii a/(Mh)}\bigr)$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_11_34_a`, proof in `Library/Steps/Join68.lean`
- `ClusterFan.Theorem_11_34_b`, proof in `Library/Steps/Ncfull.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-9-1"></a>
## Theorem 9.1 of the fan paper

Printed text (label `thm:perm`):

> Let $T$ be an automorphism of $\CPF(W)$ and $\pi$ a permutation of $\{1,\dots,m\}$ such that $T$ maps $\CPF(W_k)$ onto $\CPF(W_{\pi(k)})$ for each $k$. For each cycle of $\pi$, of length $r$, suppose that for one element $k$ of the cycle there are $\nu\in\{1,2\}$, an isometry $g$ of $V_k$ with $gW_kg^{-1}=W_k$ and an integer $j\equiv e(g)\pmod2$ such that one of the maps
> \begin{equation}
> Qz=\zeta_k^{j}gz\qquad\text{and}\qquad Qz=\zeta_k^{j}g\overline z\qquad(z\in V_k\otimes\C)
> \end{equation}
> satisfies $Q\rho_\nu(v)=\rho_\nu(T^rv)$ for all vertices $v$ of $\CPF(W_k)$. Then $\Orb_T(\CPF(W))$ is pure and Cohen-Macaulay over $\Z$. The assumption holds in particular if the automorphism $T^r$ of $\CPF(W_k)$ has the form $F\circ u$ with $F\in\langle R,S_1\rangle$ and $u\in W_k$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_7_3_a`, proof in `Library/Steps/Viii1step.lean`
- `ClusterFan.Theorem_7_3_b`, proof in `Library/Steps/Fanperm.lean`
- `ClusterFan.Reducible_groups`, proof in `Library/Steps/Fanred.lean`

Note: the general form: Reducible_groups; the last sentence: Theorem_7_3_a and Theorem_7_3_b.

Reader's comparison of `ClusterFan.Reducible_groups`: **SAME**. Same assumption on one element of each cycle, both maps of (retmap), j = e(g) mod 2, same conclusion. The last printed sentence (T^r = F u) is not in this Lean theorem.

Hypotheses: no published theorem is assumed.

<a id="fan-9-2"></a>
## Theorem 9.2 of the fan paper

Printed text (label `thm:cmred`):

> For each $k$ let $j_k$ be an integer with $j_k\equiv e_k\pmod2$. Let $T$ be the real linear map of $\VC$ that is $z\mapsto\zeta_k^{j_k}gz$ or $z\mapsto\zeta_k^{j_k}g\overline z$ on $V_k\otimes\C$, where the choice can depend on $k$. Let $\nu\in\{1,2\}$. Then there is an automorphism $T_\nu$ of $\CPF(W)$ with $T\rho_\nu(v)=\rho_\nu(T_\nu v)$ for all vertices $v$, and $\Orb_{T_\nu}(\CPF(W))$ is pure and Cohen-Macaulay over $\Z$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_7_7`, proof in `Library/Steps/Fangapa.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-9-3"></a>
## Corollary 9.3 of the fan paper

Printed text (label `wl:cm`):

> Let $H$ be a set of pairs $(j,w)$ with $j\in\Z$ and $w\in W$, let $K$ be the orbit complex on $\CPF(W)$ of the group generated by the $R^j\circ w$, $(j,w)\in H$, and let $s=\dim K+1$ be the number of Theorem 8.1 for $Y=V$. Let $A$ be a face of $K$ with $m$ atoms. Then $m\le s$, and $\lk_KA$ is pure of dimension $s-m-1$ and Cohen-Macaulay over $\Z$. The group $\Ht_{s-m-1}(\lk_KA;\Z)$ is free of finite rank, and $\Ht_i(\lk_KA;\Z)=0$ for all $i\ne s-m-1$. The link $\lk_KA$ is homotopy equivalent to a wedge of spheres of dimension $s-m-1$, and their number is the rank of this group.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_7_8_a`, proof in `Library/Steps/Fangapb.lean`
- `ClusterFan.Corollary_7_8_b`, proof in `Library/Steps/Fcjoinb.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-9-4"></a>
## Lemma 9.4 of the fan paper

Printed text (label `wl:compat`):

> Let $J\subset I$, and let $b\ne b'$ be almost positive roots of $W_J$, that is, almost positive roots of $W$ that lie in $V_J$. If $b$ and $b'$ belong to one irreducible component of $W_J$, then they are compatible for $W$ if and only if they are compatible for this component.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_7_9`, proof in `Library/Steps/E4ab.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-9-5"></a>
## Lemma 9.5 of the fan paper

Printed text (label `wl:link`):

> Let $\tau$ be a face of $\CPF(W)$ with $\mu$ vertices. There are $J\subset I$ with $n-\mu$ elements and $y\in W$ such that $W_\tau=yW_Jy^{-1}$, and there is an isomorphism
> \[
> \Phi:\CPF(W_\tau)\to\lk_{\CPF(W)}\tau\qquad\text{with}\quad\Phi(gx)=g\,\Phi(x)
> \]
> for all $g\in W_\tau$ and all vertices $x$ of $\CPF(W_\tau)$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_7_10`, proof in `Library/Steps/Rotlinks.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-9-6"></a>
## Theorem 9.6 of the fan paper

Printed text (label `wl:thm`):

> In this situation the following statements hold.
> \begin{enumerate}
> \item There is a permutation $\pi$ of $\{1,\dots,r\}$ with $uW_ku^{-1}=W_{\pi(k)}$ for all $k$.
> \end{enumerate}
> Let $r_k$ be the length of the cycle of $\pi$ that contains $k$, and put $\delta_k=\dim_\C\{z\in V_k\otimes\C:\theta^{r_k}z=z\}$. Let $Q\subset\{1,\dots,r\}$ be a set that contains exactly one element of each cycle of $\pi$.
> \begin{enumerate}
> \setcounter{enumi}{1}
> \item For each $k$ the complex $\Orb_{T^{r_k}}(X_k)$ is pure of dimension $\delta_k-1$ and Cohen-Macaulay over $\Z$. Its reduced homology is free of a finite rank $n_k$ in the degree $\delta_k-1$ and $0$ in all other degrees.
> \item We have $m+\sum_{k\in Q}\delta_k=s$, and the rank of $\Ht_{s-m-1}(\lk_KA;\Z)$ is $\prod_{k\in Q}n_k$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_7_11`, proof in `Library/Steps/Fangapb.lean`

Note: the earlier part (4) is now in Theorem 9.7.

Hypotheses: no published theorem is assumed.

<a id="fan-9-7"></a>
## Theorem 9.7 of the fan paper

Printed text (label `thm:alllinks`):

> For each $k$ the number $n_k$ of Theorem \textup{9.6(2)} is $(h_k+1)^{\delta_k}$. So for all $j\in\Z$ and $u\in W$ and for each face $A$ of $K$, the group $\Ht_{s-m-1}(\lk_KA;\Z)$ is free of rank
> \[
> \prod_{k\in Q}(h_k+1)^{\delta_k} .
> \]
> If $j=0$, so that $T=u$ and $s=\dim\ker(u-1)$, then $\pi$ is the identity and $Q=\{1,\dots,r\}$, and $\delta_k$ is the dimension of the space of the fixed points of $u$ in $V_k$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_7_16_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Theorem_7_16_b`, proof in `Library/Steps/Linkfull.lean`
- `ClusterFan.Theorem_7_16_c`, proof in `Library/Steps/Linkfull.lean`
- `ClusterFan.Theorem_7_16_d`, proof in `Library/Steps/Linkfull.lean`
- `ClusterFan.Theorem_7_16_e`, proof in `Library/Steps/Linkfull.lean`
- `ClusterFan.Theorem_7_16_f`, proof in `Library/Steps/Rotlinks.lean`
- `ClusterFan.Theorem_7_16_g`, proof in `Library/Steps/Fangapb.lean`
- `ClusterFan.Theorem_7_11`, proof in `Library/Steps/Fangapb.lean`

Note: for j = 0, Theorem_7_11 says that s = dim ker(u - 1) and gives the rank as the product over all components k, with the dimension of the space of the fixed points of u in V_k as the exponent. The clause of the last sentence that pi is the identity and Q = {1,...,r} has no Lean statement of its own; it is only a step in the proof of Theorem_7_16_f (wform_proof in Library/Steps/Rotlinks.lean).

Hypotheses: no published theorem is assumed.

<a id="fan-9-8"></a>
## Example 9.8 of the fan paper

Printed text (label `wl:ex`):

> Let $W$ be of type $A_3$, with the nodes $1$, $2$, $3$ in this order along the diagram, so $h=4$. Let $T=R^3\circ w_0$. We have $w_0\omega_2=-\omega_2$ and $2^*=2$. For a place $x=(t,2)$ we get $R^3[x;y]=[\sh x;y]=[x;-y]$, so $T$ fixes the vertex $v=[x;\omega_2]$. For $\tau=\{v\}$ the components $W_1$ and $W_2$ of $W_\tau$ have the simple roots $\alpha_1$ and $\alpha_3$, and $h_1=2$. As $\zeta^6=-1$, the map $\theta=-w_0$ exchanges $\alpha_1$ and $\alpha_3$ and fixes $\alpha_2$. So $\pi$ exchanges the two components, $r_1=2$, $s=2$ and $\delta_1=\dim V_1=1$. By Theorem 9.7 the link of $v$ in $\Orb_T(\CPF(W))$ has a top homology group of rank $(h_1+1)^{\delta_1}=3$. This link has the dimension $s-m-1=0$, so it consists of four points.

Status: formal proof.

Lean:

- `ClusterFan.Example_7_12`, proof in `Library/Steps/Fangapbx.lean`
- `ClusterFan.Theorem_7_16_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Theorem_7_16_b`, proof in `Library/Steps/Linkfull.lean`
- `ClusterFan.Theorem_7_16_c`, proof in `Library/Steps/Linkfull.lean`
- `ClusterFan.Theorem_7_16_d`, proof in `Library/Steps/Linkfull.lean`
- `ClusterFan.Theorem_7_16_e`, proof in `Library/Steps/Linkfull.lean`
- `ClusterFan.Theorem_7_16_f`, proof in `Library/Steps/Rotlinks.lean`
- `ClusterFan.Theorem_7_16_g`, proof in `Library/Steps/Fangapb.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-9-9"></a>
## Proposition 9.9 of the fan paper

Printed text (label `prop:linkform`):

> Let $K$, $E$ and $s\ge1$ be as in Theorem 8.1.
> \begin{enumerate}
> \item The form $\Lambda_K$ is perfect over $\Z$: for each homomorphism $\ell\colon\Ht_{s-1}(K;\Z)\to\Z$ there is exactly one $x$ with $\ell(z)=\Lambda_K(x,z)$ for all $z$, and there is exactly one $x'$ with $\ell(z)=\Lambda_K(z,x')$ for all $z$.
> \item $R$ induces an automorphism of $K$, and $\Lambda_K(x,z)=(-1)^s\Lambda_K(Rz,x)$ for all $x$ and $z$.
> \item Let $K=\CPF(W)$, so that $s=n$. Then $\Lambda_K(wx,wz)=\Lambda_K(x,z)$ for all $w\in W$, and $\Lambda_K(S_1x,S_2z)=(-1)^n\Lambda_K(x,z)$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Proposition_7_13_a`, proof in `Library/Steps/Fcjoind.lean`
- `ClusterFan.Proposition_7_13_b`, proof in `Library/Steps/Fcjoinb.lean`
- `ClusterFan.Proposition_7_13_c`, proof in `Library/Steps/Linkg.lean`
- `ClusterFan.Proposition_7_13_d`, proof in `Library/Steps/Linkd.lean`
- `ClusterFan.Proposition_7_13_e`, proof in `Library/Steps/Fangapb.lean`
- `ClusterFan.Proposition_7_13_f`, proof in `Library/Steps/Fanzeta.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-10-1"></a>
## Section 10.1 of the fan paper, "The complexes" (no numbered statement)

The text says that the pairs of a coset and a set of labels, by which T. Douvropoulos and M. Josuat-Vergès define their complexes and posets, are the faces of the complexes of the fan paper, for each $m\ge1$; the bijection keeps the inclusions in both directions and commutes with $W$.

Status: formal proof.

Lean:

- `ClusterFan.Section_10_1_complexes`, proof in `Library/Steps/PrintCmp.lean`

Note: not a numbered statement: the part "The complexes" of Section 10.1, for every m >= 1. The definitions of the cited paper are written in `Library/Steps/PrintCmp.lean`; Lean cannot check that they are those of that paper.

Reader's comparison of `ClusterFan.Section_10_1_complexes`: **EQUAL**. The part "The complexes".

Hypotheses: no published theorem is assumed.

<a id="fan-11-1"></a>
## Theorem 11.1 of the fan paper

Printed text (label `uq:det`):

> Let $E$ be a real vector space of finite dimension $N$. Let $K_1$ and $K_2$ be finite simplicial complexes on disjoint vertex sets. Let $n_1,n_2\ge0$ be integers with $n_1+n_2=N$, and suppose that each face of $K_i$ has at most $n_i$ vertices, for $i=1,2$. For each vertex $v$ of $K_1$ and of $K_2$ let $\rho(v)$ be a vector in $E$. There is at most one complete simplicial fan $\Sigma$ in $E$ with the following properties.
> \begin{enumerate}
> \item The vectors $\rho(v)$, for the vertices $v$ of $K_1$ and of $K_2$, span pairwise different rays, and these are the rays of $\Sigma$.
> \item For $i=1$ and for $i=2$, and for each set $A$ of vertices of $K_i$, the vectors $\rho(v)$, $v\in A$, span a cone of $\Sigma$ if and only if $A$ is a face of $K_i$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_12_1`, proof in `Library/Steps/Fanuniq.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-11-2"></a>
## Definition 11.2 of the fan paper

Printed text (label `uq:def`):

> A \emph{labelled fan} for $(W,m)$ is a pair $(\Sigma,\mathbf r)$ of a complete simplicial fan $\Sigma$ in $\VC$ and a family $\mathbf r$ of vectors $\mathbf r_\nu(v)\in\VC$, for $\nu=1,2$ and the vertices $v$ of $K$, with the following properties.
> \begin{enumerate}
> \item The vectors $\mathbf r_\nu(v)$ span pairwise different rays, and these are the rays of $\Sigma$.
> \item For $\nu=1$ and for $\nu=2$, and for each set $A$ of vertices of $K$, the vectors $\mathbf r_\nu(v)$, $v\in A$, span a cone of $\Sigma$ if and only if $A$ is a face of $K$.
> \item $\Sigma$ is invariant under the maps $z\mapsto wz$, $w\in W$, under $z\mapsto\zeta z$ and under $z\mapsto\overline z$. For all $v$, all $w\in W$ and $\nu=1,2$,
> \[
> w\,\mathbf r_\nu(v)\sim\mathbf r_\nu(wv),\quad\zeta\,\mathbf r_1(v)\sim\mathbf r_2(v),\quad\zeta\,\mathbf r_2(v)\sim\mathbf r_1(Rv),\quad\overline{\mathbf r_\nu(v)}\sim\mathbf r_\nu(S_\nu v) .
> \]
> \end{enumerate}

Status: definition, nothing to prove.

Lean, theorems that belong to this definition:

- `ClusterFan.Definition_12_2`, proof in `Library/Steps/Fanuniq.lean`

<a id="fan-11-3"></a>
## Theorem 11.3 of the fan paper

Printed text (label `uq:thm`):

> Let $W$ be a finite irreducible reflection group of rank $n\ge1$, with either colouring, and let $m\ge1$.
> \begin{enumerate}
> \item There is at most one complete simplicial fan $\Sigma$ in $\VC$ with the following two properties. Its rays are the rays spanned by the vectors $\rho_1(v)$ and $\rho_2(v)$, for the vertices $v$ of $K$. For $\nu=1$ and for $\nu=2$, and for each set $A$ of vertices of $K$, the vectors $\rho_\nu(v)$, $v\in A$, span a cone of $\Sigma$ if and only if $A$ is a face of $K$.
> \item Let $(\Sigma,\mathbf r)$ be a labelled fan for $(W,m)$. Then $\Sigma=\Fan_m$, and there is one sign $\epsilon\in\{1,-1\}$ such that $\mathbf r_\nu(v)\sim\epsilon\rho_\nu(v)$ for all vertices $v$ of $K$ and $\nu=1,2$.
> \item Let $\epsilon\in\{1,-1\}$. For $\nu=1,2$ and each vertex $v$ of $K$ let $\mathbf r_\nu(v)$ be a positive multiple of $\epsilon\rho_\nu(v)$, where the factor can depend on $\nu$ and $v$. Then $(\Fan_m,\mathbf r)$ is a labelled fan for $(W,m)$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_12_3_a`, proof in `Library/Steps/Fanuniq.lean`
- `ClusterFan.Theorem_12_3_b`, proof in `Library/Steps/Fcjoinf.lean`
- `ClusterFan.Theorem_12_3_c`, proof in `Library/Steps/Fanone.lean`
- `ClusterFan.Positive_factors`, proof in `Library/Steps/Fanposfac.lean`

Note: (1), (2): Theorem_12_3_a, Theorem_12_3_b and Theorem_12_3_c; (3): Positive_factors.

Reader's comparison of `ClusterFan.Positive_factors`: **SAME**. The Lean definition of a labelled fan does not list "pairwise different rays"; this follows from its cone intersection condition. Factors depend on nu and v, as printed.

Hypotheses: no published theorem is assumed.

<a id="fan-12-1"></a>
## Corollary 12.1 of the fan paper

Printed text (label `cor:fusscount`):

> Let $W$ be irreducible of rank $n\le2$, with either colouring, and let $m\ge1$. The number of maximal cones of $\Fan_m$ is $4m+4$ for $n=1$ and $2h(mh+2)(2m+h)$ for $n=2$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_9_4_a`, proof in `Library/Steps/Join68.lean`
- `ClusterFan.Theorem_9_4_b`, proof in `Library/Steps/Fangapc.lean`
- `ClusterFan.Theorem_9_4_c`, proof in `Library/Steps/Fangapc.lean`

Note: part (4) of the earlier Theorem 9.4.

Hypotheses: no published theorem is assumed.

<a id="fan-12-2"></a>
## Theorem 12.2 of the fan paper

Printed text (label `thm:cox`):

> Let $c$ be a product of the simple reflections of $W$ in any order, and let $\xi$ be a height function of $c$. There are $g\in W$ and $\delta\in\{0,1\}$ such that $c=g\gamma g^{-1}$ and such that $(t,i)\mapsto(t+\delta,i)$ is a bijection from the places of $\xi$ onto the places of Section 1.1 with
> \begin{equation}
> l^\xi_{(t,i)}=g\,l_{(t+\delta,i)},\qquad d^\xi_{(t,i)}=g\,d_{(t+\delta,i)} .
> \end{equation}
> This bijection commutes with $\sh$, it carries compatible labels to compatible labels and clusters to clusters, and corresponding pairs of clusters have the same numbers $G_{ab}$ and $E_{ab}$. In particular Theorem A holds for the places of $\xi$ with the same interval, and $\Fan_\xi=\Fan(W)$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_9_6_a`, proof in `Library/Steps/Viii1step.lean`
- `ClusterFan.Theorem_9_6_b`, proof in `Library/Steps/Ftcox.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-12-3"></a>
## Theorem 12.3 of the fan paper

Printed text (label `thm:wmo`):

> Let $W$ be a finite irreducible reflection group with either colouring.
> \begin{enumerate}
> \item Let $C$ and $D$ be clusters. If $[k]_m$ with $k\ge1$ divides $P_{C,D}$, then $k\le h+1$. If $\Psi_q$ with $q\ge3$ divides $P_{C,D}$, then $q$ is in the range.
> \item If the matrix $(G_{ab})$ of $(C,D)$ has exactly one transversal $\tau$, then $P_{C,D}=\prod_{b\in D}[E_{\tau(b)b}]_m$.
> \item Let $W$ be crystallographic. Then each $P_{C,D}$ is a monic polynomial with integer coefficients. All complex zeros of $P_{C,D}$ are real if and only if $P_{C,D}$ is a product of polynomials $\Psi_q$ with $q\ge3$ in the range. The empty product $1$ is allowed.
> \item Let $W$ be crystallographic, and let the diagram have an edge of order $3$. For $k\ge1$ the polynomial $[k]_m$ divides $P_{C,D}$ for some clusters $C$ and $D$ if and only if $k\le h+1$. Let $q\ge3$, and let $p$ be prime to $q$. Then $\Psi_q$ divides $P_{C,D}$ for some clusters $C$ and $D$ if and only if $q$ is in the range. Also $2\cos(2\pi p/q)$ is a zero of $P_{C,D}$ for some clusters $C$ and $D$ if and only if $q$ is in the range.
> \item Let $C$ and $D$ be clusters, and let $C^-$ be the cluster of the labels of the places $a$ with $a^+\in C$. Then
> \[
> \det\bigl([h+2-E_{ab}]_m\,G_{ab}\bigr)=\det(G_{ab})\,P_{D,C^-},
> \]
> where $G_{ab}$ and $E_{ab}$ belong to the pair $(C,D)$. For $m=2\cos(\pi j/(h+2))$ with an integer $j$, $0<j<h+2$, we have
> \[
> P_{D,C^-}(m)=\bigl(-(-1)^j\bigr)^n\,P_{C,D}(m) .
> \]
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_9_12_a`, proof in `Library/Steps/Moorders.lean`
- `ClusterFan.Theorem_9_12_b`, proof in `Library/Steps/Moallpairs.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-12-4"></a>
## Lemma 12.4 of the fan paper

Printed text (label `lem:wmo-pair`):

> Let $x$ and $x'$ be places with $\ip{d_x}{l_{x'}}=-1$, and let $u=t_{x'}-t_x$ satisfy $2\le u\le h$.
> \begin{enumerate}
> \item We have $d_x+d_{x'}=\sum_{z\in Z}e_zd_z$ with $e_z>0$, where $Z$ is a finite set of lifts of pairwise compatible labels, and $t_x<t_z<t_{x'}$, $\ip{d_z}{l_{x'}}=0$ and $\ip{d_x}{l_z}=0$ for all $z\in Z$.
> \item There are clusters $C$ and $D$ such that $[u+1]_m$ divides $P_{C,D}$. There are also clusters $C$ and $D$ such that $[h+1-u]_m$ divides $P_{C,D}$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_9_13`, proof in `Library/Steps/Moorders.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-12-5"></a>
## Corollary 12.5 of the fan paper

Printed text (label `cor:wmo-gap`):

> Let $s$ and $y$ be places with $\ip{d_y}{l_s}=1$ and $0\le g\le h-2$, where $g=t_y-t_s$. Then each of $[g+1]_m$ and $[g+3]_m$ divides $P_{C,D}$ for some clusters $C$ and $D$.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_9_14`, proof in `Library/Steps/Sec9x.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-12-6"></a>
## Lemma 12.6 of the fan paper

Printed text (label `lem:wmo-e`):

> Let $W$ be crystallographic, and let $N$ contain an edge $\{e_0,e_1\}$ of order $3$. Let $R$ be the set of the roots $w\alpha_i$ with $w\in W$ and $i\in N$. For $\beta\in R$ write $\beta=\sum_i\beta_i\alpha_i$.
> \begin{enumerate}
> \item For $\beta\in R$ we have $\beta_i\in\Z$ for $i\in N$, and $\beta_i\neq0$ for at least one $i\in N$.
> \item There are a node $e\in N$ and a root $\vartheta\in R$ such that $\beta_e\in\{0,1\}$ for each positive root $\beta\in R$ with $\beta\neq\vartheta$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_9_15`, proof in `Library/Steps/Sec9x.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-12-7"></a>
## Lemma 12.7 of the fan paper

Printed text (label `lem:wmo-k`):

> Let $W$ be crystallographic with an edge of order $3$, and let $3\le k\le h-1$. There are places $s$ and $y$ with $t_y-t_s\in\{k-1,k-3\}$ and $\ip{d_y}{l_s}=1$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_9_16`, proof in `Library/Steps/Sec9x.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-13-1"></a>
## Example 13.1 of the fan paper (rank one)

Printed text (label `ex:A1`):

> Let $W$ be of type $A_1$ with $I=I_0$. Then $h=2$, $L=4$ and $\zeta=e^{\pi\ii/4}$. The places are at the even times, and there are two labels, with the lifts $(0,1)$ and $(2,1)$ in $[0,3]$ and the almost positive roots $-\alpha_1$ and $\alpha_1$. Each of them is a cluster. With $\omega=\omega_1$, the rays of the first copy are $\pm\omega$ and $\pm\ii\omega$, and the rays of the second copy are $\pm\zeta\omega$ and $\pm\zeta^{3}\omega$. The fan has the eight sectors between neighbouring rays as its maximal cones (Figure 2). For $C=D$ the sectors are those spanned by $u$ and $\zeta u$, and for $C\neq D$ the matrix $(G_{ab})$ is $(-1)$ with $E=3$, and the sectors are those spanned by $u$ and $-\zeta^3u=\zeta^{-1}u$. The number $\sin(3\theta)$ is positive for $0<\theta<\pi/3$; here $\theta=\pi/4$.

Status: formal proof.

Lean:

- `ClusterFan.Example_8_1_a`, proof in `Library/Steps/Fanex.lean`
- `ClusterFan.Example_8_1_b`, proof in `Library/Steps/Fanexb.lean`
- `ClusterFan.Example_8_1_c`, proof in `Library/Steps/Fandet.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-13-2"></a>
## Example 13.2 of the fan paper (rank two)

Printed text (label `ex:I2`):

> Let $W$ be of type $I_2(m)$ with $m\ge3$. Then $h=m$, there are $m+2$ labels, and the orbit of each fundamental weight has $m$ elements. So $\CPF(W)$ has $m(m+2)$ vertices and $2m(m+2)$ edges. The complex of the fan triangulates $S^3$. It has $2m(m+2)$ vertices and $2m(m+2)^2$ tetrahedra, so it has $4m(m+2)^2$ triangles, and by Euler's formula it has $2m(m+2)(m+3)$ edges. For $m=3$ these numbers are $30$, $150$, $300$ and $180$.

Status: formal proof.

Lean:

- `ClusterFan.Example_8_2_a`, proof in `Library/Steps/Fanex.lean`
- `ClusterFan.Example_8_2_b`, proof in `Library/Steps/L90sph.lean`
- `ClusterFan.Example_8_2_c`, proof in `Library/Steps/Fanex.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-13-3"></a>
## Example 13.3 of the fan paper (type $A_2$)

Printed text (label `ex:A2`):

> Let $I_0=\{1\}$ and $I_1=\{2\}$. Table 1 lists the places at the times $0,\dots,4$. Let $C$ be the cluster of the places at the times $0$ and $1$, and $D$ the cluster of the places $b=(2,1)$ and $b'=(3,2)$. The roots are
> \[
> d_b=\alpha_2=-d_{(0,1)}+d_{(1,2)},\qquad d_{b'}=-\alpha_1=-d_{(0,1)} .
> \]
> So, with the rows in the order $(0,1)$, $(1,2)$,
> \[
> (G_{ab})=\begin{pmatrix}-1&-1\\1&0\end{pmatrix},\qquad(\sin(\theta E_{ab})\,G_{ab})=\begin{pmatrix}-\sin3\theta&-\sin4\theta\\\sin2\theta&0\end{pmatrix} .
> \]
> The determinants are $1$ and $\sin2\theta\,\sin4\theta$. The second one is positive for $0<\theta<\pi/4=\pi/(h+1)$ and is $0$ at $\theta=\pi/4$. Here $\det(m-\Mo)=m^2(m^2-2)$, with the largest zero $\sqrt2=2\cos(\pi/4)$.

Status: formal proof.

Lean:

- `ClusterFan.Example_8_3`, proof in `Library/Steps/Fanexb.lean`

Hypotheses: no published theorem is assumed.

<a id="fan-13-4"></a>
## Question 13.4 of the fan paper

Printed text:

> Are the complexes $\Orb_{R^j\circ w}(\CPF(W))$ of Theorem D shellable when the number $e^{2\pi\ii j/(h+2)}$ is not real? The answer is yes if the multiplicity $s$ of Theorem D is at most $2$: the complex then has dimension at most $1$, and a Cohen-Macaulay complex of dimension $1$ is a connected graph without isolated vertices, so it is shellable. We do not answer the question for $s\ge3$. We do not treat here the cases in which this number is real. Among them is the case $j=0$ and $w=1$, where the complex is $\CPF(W)$, whose shellability is asked for in [17, Open problem 10.4]. Williams states, with a computational supplement, that his cluster parking complexes are vertex-decomposable, and hence shellable, for suitable words [39, Section 9.2]; see Section 1.4.

Status: question of the paper, no claim.

Lean, theorems for the known facts that the text states:

- `ClusterFan.Question_8_8_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Question_8_8_b`, proof in `Library/Steps/Rem8.lean`
- `ClusterFan.Question_8_8_c`, proof in `Library/Steps/Rem8.lean`
- `ClusterFan.Question_8_8_d`, proof in `Library/Steps/Rem8.lean`
- `ClusterFan.Question_8_8_e`, proof in `Library/Steps/Rem8.lean`
- `ClusterFan.Question_8_8_f`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Question_8_8_g`, proof in `Library/Steps/Rem1.lean`
- `ClusterFan.Question_8_8_h`, proof in `Library/Steps/Rowdim4.lean`
- `ClusterFan.Question_8_8_i`, proof in `Library/Steps/Join3b.lean`
- `ClusterFan.Question_8_8_j`, proof in `Library/Steps/L85real.lean`
- `ClusterFan.Question_8_8_k`, proof in `Library/Steps/L85real.lean`
- `ClusterFan.Question_8_8_l`, proof in `Library/Steps/L85real.lean`
- `ClusterFan.Question_8_8_m`, proof in `Library/Steps/P3ht.lean`
- `ClusterFan.Question_8_8_n`, proof in `Library/Steps/Fangapb.lean`

Note: a question, no claim; the theorems are the known facts that its text states.

<a id="fan-13-5"></a>
## Question 13.5 of the fan paper

Printed text:

> The operator $\Mo$ of Section 4.2 depends only on the pair $(C,D)$, and its eigenvalues need not be real: for type $A_3$ the polynomial $\det(m-\Mo)=(m^2-1)(m^4-2m^2-1)$ occurs. Here $m$ is the variable $\mu$ of Proposition 4.4, not a Fuss parameter. Which polynomials $\det(m-\Mo)$ occur, and is there a direct description of the space $\cV$ in terms of the two clusters? Theorem 12.3 gives a part of the answer to the first question. Proposition 4.13 gives the degree of the polynomial, and it identifies each space $\cV_s$ with the image of $1-r_s$ for a transition element $r_s$ of the two clusters. Both questions are open. The polynomials do not depend on the choice of the Coxeter element: if we replace $\gamma$ by a product of the simple reflections in another order, the same polynomials occur (Theorem 12.2).

Status: question of the paper, no claim.

Lean, theorems for the known facts that the text states:

- `ClusterFan.Question_8_9_a`, proof in `Library/Steps/Fanchar.lean`
- `ClusterFan.Question_8_9_b`, proof in `Library/Steps/Rem8.lean`
- `ClusterFan.Question_8_9_c`, proof in `Library/Steps/Rem8.lean`
- `ClusterFan.Question_8_9_d`, proof in `Library/Steps/Ftcox.lean`

Note: a question, no claim; the theorems are the known facts that its text states.

<a id="fan-13-6"></a>
## Example 13.6 of the fan paper (type $A_3$)

Printed text (label `wx:ex`):

> Let $W=\mathfrak S_4$ permute the coordinates of $\R^4$, and let $V$ be the space of the vectors with the coordinate sum $0$. For $A\subset\{1,2,3,4\}$ let $A^c$ be the complement of $A$. Let $e_A\in V$ be the orthogonal projection of the vector whose coordinates are $1$ at $A$ and $0$ at $A^c$. So $e_{A^c}=-e_A$. We write $e_{13}$ for $e_{\{1,3\}}$, and so on. Let $\alpha_i=e_i-e_{i+1}$, $I_0=\{2\}$ and $I_1=\{1,3\}$. Then $h=4$, $\omega_i=e_{\{1,\dots,i\}}$, and $W\omega_i$ is the set of all $e_A$ with $|A|=i$.
> \emph{The complex.} In type $A$ the faces of $\CPF(W)$ are the labelled dissections of a polygon [17, Sections 1.3 and 3.2], and the dihedral group acts by the symmetries of the polygon [26, Section 6]. We give this model in terms of places. In this example a \emph{label} is one of the numbers $1,2,3,4$, and not an orbit of $\sh$ as in Section 2. Let the corners of a hexagon be numbered by $\Z/6$ in the cyclic order. A \emph{labelled dissection} is a set of diagonals that do not cross, with a distribution of the labels to its polygons such that each polygon with $k+2$ corners gets $k$ labels. If we remove a diagonal, the two polygons at this diagonal are joined, and so are their sets of labels.
> The vertex $[(t,i);e_A]$ is the diagonal with the ends $\frac{t-i}2$ and $\frac{t+i}2+1$. The polygon with the $i+2$ corners $\frac{t-i}2,\frac{t-i}2+1,\dots,\frac{t+i}2+1$ gets the labels in $A$, and the other polygon gets the labels in $A^c$. As $\sh(t,i)=(t+6,4-i)$ and $-e_A=e_{A^c}$, this does not depend on the place that represents the vertex. The nine places $x$ at the times $0,\dots,5$ give the nine diagonals:
> \begin{center}
> \small\setlength{\tabcolsep}{4pt}
> \begin{tabular}{lccccccccc}
> \toprule
> $x$ & $(0,2)$ & $(1,1)$ & $(1,3)$ & $(2,2)$ & $(3,1)$ & $(3,3)$ & $(4,2)$ & $(5,1)$ & $(5,3)$ \\
> \midrule
> diagonal & $\{2,5\}$ & $\{0,2\}$ & $\{3,5\}$ & $\{0,3\}$ & $\{1,3\}$ & $\{0,4\}$ & $\{1,4\}$ & $\{2,4\}$ & $\{1,5\}$ \\
> $l_x$ & $e_{12}$ & $e_1$ & $e_{123}$ & $e_{13}$ & $e_3$ & $e_{134}$ & $e_{34}$ & $e_4$ & $e_{234}$ \\
> \bottomrule
> \end{tabular}
> \end{center}
> By (5.9), $R$, $S_1$ and $S_2$ act on the corners by $k\mapsto k+1$, $k\mapsto1-k$ and $k\mapsto-k$, and the labels move with the polygons. The group $W$ permutes the labels.
> Two places are lifts of compatible orbits of $\sh$ if and only if their diagonals do not cross. By the rotation $R$ it is enough to compare the place $(1,1)$, where $d_{(1,1)}=e_1-e_3$, with the places at the times $1,\dots,6$, and the place $(0,2)$, where $d_{(0,2)}=e_2-e_3$, with $(2,2)$ and $(4,2)$. Here $l_{(6,2)}=e_{24}$, and the other vectors are in the list. So the clusters are the $14$ triangulations. The clusters
> \begin{gather*}
> \{(0,2),(1,1),(1,3)\},\quad\{(1,1),(1,3),(2,2)\},\\
> \{(1,1),(2,2),(3,3)\},\quad\{(1,1),(3,3),(5,1)\}
> \end{gather*}
> represent their classes under rotation, which have $3$, $3$, $6$ and $2$ elements. For each of them the list shows that the vertices in $[C,1]_0$ give four different labels to the four triangles. So the facets $[C,g]_0$, $g\in W$, are the $24$ labellings of the triangulation.
> There are six diagonals that cut off a triangle, with $4$ labellings each, and three diagonals $\{k,k+3\}$, with $6$ labellings each. So $\CPF(W)$ has $24+18=42$ vertices. Each triangulation contains three pairs of diagonals, and each pair is in two triangulations. So there are $21$ pairs, with $12$ labellings each, and $\CPF(W)$ has $252$ edges and $14\cdot24=336$ triangles.
> \emph{Numbers of $w$.} Let $\ell_1$ be the number of the labels that $w$ fixes, and $\ell_2$ the number of the labels in the $2$-cycles of $w$. Let $p$ and $q$ be the numbers of the sets $A$ of two labels with $wA=A$ and with $wA=A^c$. For $w=1$, $(12)$, $(12)(34)$, $(123)$ and $(1234)$ the numbers $(\ell_1,\ell_2,p,q)$ are
> \[
> (4,0,6,0),\quad(2,2,2,0),\quad(0,4,2,4),\quad(1,0,0,0),\quad(0,0,0,2).
> \]
> A vertex of an orbit complex is an orbit of diagonals that do not cross, with labels that are compatible with $w$.
> \emph{The reflections.} The map $k\mapsto1-k$ keeps $\{2,5\}$ and its two sides, and it exchanges $\{0,4\}$ and $\{1,3\}$. Every other diagonal crosses its image, and $\{2,5\}$ crosses $\{0,4\}$ and $\{1,3\}$. So $K_1$ consists of $p+\ell_2$ points.
> The map $k\mapsto-k$ keeps $\{1,5\}$ and $\{2,4\}$ and the triangles that they cut off, and it keeps $\{0,3\}$ and exchanges its two sides. It exchanges $\{0,2\}$ with $\{0,4\}$ and $\{1,3\}$ with $\{3,5\}$. The diagonals $\{1,4\}$ and $\{2,5\}$ cross. So $K_2$ has $2\ell_1+q+2\ell_2$ vertices. The five orbits of diagonals form a cycle
> \[
> \{1,5\},\quad\{2,4\},\quad\{0,2\}\,\{0,4\},\quad\{0,3\},\quad\{1,3\}\,\{3,5\},
> \]
> in which exactly the neighbours do not cross. So $K_2$ has no triangles. The first two orbits give $\ell_1(\ell_1-1)$ edges, the second and the third orbit give $\ell_1\ell_2$ edges, and so do the fifth and the first. An edge at $\{0,3\}$ needs a set $A$ with $wA=A^c$ and a label in $A$ that is in a $2$-cycle of $w$. So $w$ is conjugate to $(12)(34)$, and then each of the two neighbours of $\{0,3\}$ in the cycle gives $2q=8$ edges. By Theorem C the ranks for $K_1$ and $K_2$ are equal. The rank for $K_1$ is the number of points minus $1$ if $d=3$, and it is $1$ if $d=1$, because then $K_1=\{\emptyset\}$. This proves the left part of Table 2.
> For $w=1$ the sphere of Theorem C is the Coxeter complex (Example 7.5). If we draw it on the surface of a cube, $K_1$ is the set of the midpoints $\frac12e_A$, $|A|=2$, of the six faces, and $K_2$ is the graph of the cube, with the corners $e_A$, $|A|\in\{1,3\}$ (Figure 3). The graph is connected and has $8$ vertices and $12$ edges, so it has $5$ independent cycles, and $\Ht_0(K_1;\Z)$ and $\Ht^1(K_2;\Z)$ are both $\Z^5$.
> \emph{The rotations.} The map $R^j$ acts on the corners by $k\mapsto k+j$. As $S_1R^jS_1=R^{-j}$, the complexes for $(j,w)$ and $(-j,w)$ are isomorphic. For $j=\pm1$ each diagonal crosses its image, so the orbit complex is $\{\emptyset\}$.
> For $j=0$ the complex has $6\ell_1+3p$ vertices. If $w=(12)$, a pair of diagonals has an invariant labelling only if its quadrangle has the labels $1$ and $2$. This gives two labellings for each of the $21$ pairs, so there are $42$ edges.
> For $j=\pm2$ the diagonal $\{k,k+3\}$ crosses its image. The other diagonals form the orbits $\{0,2\}\,\{2,4\}\,\{4,0\}$ and $\{1,3\}\,\{3,5\}\,\{5,1\}$, and no face contains both. The element $w$ permutes the labels of the three triangles that are cut off, in a cycle of length $3$. So $w$ is a $3$-cycle, and each orbit has three labellings.
> For $j=3$ there are three diagonals $\{k,k+3\}$, whose sides are exchanged, and three pairs $\{k,k+2\}\,\{k+3,k+5\}$. So the complex has $3q+3\ell_2$ vertices. No face contains two different diagonals $\{k,k+3\}$ or two different pairs, and each diagonal $\{k,k+3\}$ crosses exactly one of the three pairs. For $w=(12)(34)$ this gives $3\cdot2\cdot2q=48$ edges, as for $K_2$.
> \begin{table}[ht]
> \centering
> \caption{The orbit complexes of type $A_3$ with the middle node of the diagram in $I_0$. The numbers $d$ and $s$ are those of Theorems C and D. Left: the reflections, where $K_\nu$ is the orbit complex of $S_\nu\circ w$. Right: the orbit complexes of $R^j\circ w$ with $s\ge1$, where $j$ is taken modulo $h+2=6$ and $f_i$ is the number of faces of dimension $i$. The rank is that of the reduced homology in the top dimension.}
> \small
> \setlength{\tabcolsep}{4pt}
> \begin{tabular}[t]{lccccc}
> \toprule
> & & $K_1$ & \multicolumn{2}{c}{$K_2$} & \\
> \cmidrule(lr){3-3}\cmidrule(lr){4-5}
> $w$ & $d$ & vertices & vertices & edges & rank \\
> \midrule
> $1$ & $3$ & $6$ & $\phantom08$ & $12$ & $5$ \\
> $(12)$ & $3$ & $4$ & $\phantom08$ & $10$ & $3$ \\
> $(12)(34)$ & $3$ & $6$ & $12$ & $16$ & $5$ \\
> $(123)$ & $1$ & $0$ & $\phantom02$ & $\phantom00$ & $1$ \\
> $(1234)$ & $1$ & $0$ & $\phantom02$ & $\phantom00$ & $1$ \\
> \bottomrule
> \end{tabular}\hfill
> \begin{tabular}[t]{clcrrrr}
> \toprule
> $j$ & $w$ & $s$ & $f_0$ & $f_1$ & $f_2$ & rank \\
> \midrule
> $0$ & $1$ & $3$ & $42$ & $252$ & $336$ & $125$ \\
> $0$ & $(12)$ & $2$ & $18$ & $42$ & $0$ & $25$ \\
> $3$ & $(12)(34)$ & $2$ & $24$ & $48$ & $0$ & $25$ \\
> $0$ & $(12)(34)$ & $1$ & $6$ & $0$ & $0$ & $5$ \\
> $0$ & $(123)$ & $1$ & $6$ & $0$ & $0$ & $5$ \\
> $\pm2$ & $(123)$ & $1$ & $6$ & $0$ & $0$ & $5$ \\
> $3$ & $(12)$ & $1$ & $6$ & $0$ & $0$ & $5$ \\
> $3$ & $(1234)$ & $1$ & $6$ & $0$ & $0$ & $5$ \\
> \bottomrule
> \end{tabular}
> \end{table}
> By Theorem D the dimension is $s-1$. This proves the numbers of faces in the right part of Table 2. By the same theorem the reduced homology is zero below the top dimension, so the Euler characteristic gives the ranks. For instance, $-1+42-252+336=125$, $1-18+42=25$ and $1-24+48=25$. Each rank in the right part is $5^s=(h+1)^s$, as in Theorem 8.1. For all other pairs $(j,w)$, up to conjugation in $W$, we have $s=0$, and the complex is $\{\emptyset\}$.

Status: formal proof.

Lean:

- `ClusterFan.Example_8_10_a`, proof in `Library/Steps/Exa3.lean`
- `ClusterFan.Example_8_10_b`, proof in `Library/Steps/Fangapbx.lean`
- `ClusterFan.Example_8_10_c`, proof in `Library/Steps/Exa3.lean`
- `ClusterFan.Example_8_10_d`, proof in `Library/Steps/Exa3.lean`
- `ClusterFan.Example_8_10_e`, proof in `Library/Steps/Fangapbx.lean`
- `ClusterFan.Example_8_10_f`, proof in `Library/Steps/Exa3orb.lean`
- `ClusterFan.Example_8_10_g`, proof in `Library/Steps/Exa3orb.lean`
- `ClusterFan.Example_8_10_h`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Example_8_10_i`, proof in `Library/Steps/Rem8.lean`
- `ClusterFan.Example_8_10_j`, proof in `Library/Steps/Viii10b.lean`
- `ClusterFan.Example_8_10_k`, proof in `Library/Steps/Exa3orb.lean`
- `ClusterFan.Example_8_10_l`, proof in `Library/Steps/Exa3.lean`
- `ClusterFan.Example_8_10_m`, proof in `Library/Steps/Exa3.lean`
- `ClusterFan.Example_8_10_n`, proof in `Library/Steps/Exa3.lean`
- `ClusterFan.Example_8_10_o`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Example_8_10_p`, proof in `Library/Steps/L80sgn.lean`
- `ClusterFan.Example_8_10_q`, proof in `Library/Steps/Fanjoin.lean`
- `ClusterFan.Example_8_10_r`, proof in `Library/Steps/Exa3.lean`
- `ClusterFan.Example_8_10_s`, proof in `Library/Steps/Fangapb.lean`
- `ClusterFan.Example_8_10_t`, proof in `Library/Steps/Exa3orb.lean`
- `ClusterFan.Example_8_10_u`, proof in `Library/Steps/Exa3orb.lean`
- `ClusterFan.Example_8_10_v`, proof in `Library/Steps/Exa3orb.lean`
- `ClusterFan.Example_8_10_w`, proof in `Library/Steps/Exa3orb.lean`
- `ClusterFan.Example_8_10_x`, proof in `Library/Steps/Exa3orb.lean`
- `ClusterFan.Example_8_10_y`, proof in `Library/Steps/Exa3.lean`
- `ClusterFan.Example_8_10_z`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Example_8_10_za`, proof in `Library/Steps/Fangapb.lean`
- `ClusterFan.Example_8_10_zb`, proof in `Library/Steps/Exa3orb.lean`
- `ClusterFan.Example_8_10_zc`, proof in `Library/Steps/Fangapb.lean`
- `ClusterFan.Example_8_10_zd`, proof in `Library/Steps/Fanjoin.lean`
- `ClusterFan.Example_8_10_ze`, proof in `Library/Steps/Join7a.lean`
- `ClusterFan.Example_8_10_zf`, proof in `Library/Steps/P4nfeven.lean`
- `ClusterFan.Example_8_10_zg`, proof in `Library/Steps/Fanone.lean`
- `ClusterFan.Example_8_10_zh`, proof in `Library/Steps/Fussray.lean`
- `ClusterFan.Example_8_10_zi`, proof in `Library/Steps/Rem1.lean`

Note: the sentence on the labelled dissections for all types A_n quotes the literature and has no Lean theorem.

Hypotheses: no published theorem is assumed.

# The geometry paper: *Convex polytopes and cluster stability spaces from doubled cluster fans*

<a id="geometry-a"></a>
## Theorem A of the geometry paper

Printed text (label `main:poly`):

> Let $W$ be a finite irreducible reflection group of rank $n$, with either colouring of the diagram, and let $m\ge1$.
> \begin{enumerate}
> \item Let $n\le2$, or let $W$ be of type $A_3$, or let $m=1$ and let $W$ be of type $A_4$ or $B_3$. Then $\Fan_m$ is the fan of the faces of a convex polytope with $0$ in its interior, and it is the normal fan of a convex polytope.
> \item In all other cases every convex function on $\VC$ that is linear on each cone of $\Fan_m$ is linear. So $\Fan_m$ is neither the fan of the faces of a convex polytope nor the normal fan of a convex polytope.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Solution.Theorem_GeoA`, the whole theorem in one statement (`ClusterFan.Challenge.Theorem_GeoA`, in `ClusterFan/Challenge.lean`), proof in `ClusterFan/MainTheorems/Polytopes.lean`
- `ClusterFan.Classification`, proof in `Library/Steps/Fussclass.lean`
- `ClusterFan.Classification_equivalences`, proof in `Library/Steps/Fussclass.lean`
- `ClusterFan.Proposition_9_20_b`, proof in `Library/Steps/Fanend.lean`
- `ClusterFan.Theorem_9_17_a`, proof in `Library/Steps/Fanrad.lean`
- `ClusterFan.Theorem_9_17_b`, proof in `Library/Steps/Fanthm3.lean`
- `ClusterFan.Theorem_9_17_c`, proof in `Library/Steps/Fanatypea.lean`
- `ClusterFan.Theorem_9_17_d`, proof in `Library/Steps/Fanb3h.lean`
- `ClusterFan.Theorem_9_17_e`, proof in `Library/Steps/Fantight.lean`
- `ClusterFan.Theorem_9_17_f`, proof in `Library/Steps/Fanthm2.lean`
- `ClusterFan.Theorem_9_18_a`, proof in `Library/Steps/Fanatypea.lean`
- `ClusterFan.Theorem_9_18_b`, proof in `Library/Steps/Fantight.lean`
- `ClusterFan.Theorem_9_18_c`, proof in `Library/Steps/Fanb3h.lean`
- `ClusterFan.Theorem_9_18_d`, proof in `Library/Steps/Fanb3h.lean`
- `ClusterFan.Theorem_11_35_a`, proof in `Library/Steps/Fcjoinf.lean`
- `ClusterFan.Theorem_11_35_b`, proof in `Library/Steps/Fussnp.lean`
- `ClusterFan.Theorem_11_35_c`, proof in `Library/Steps/Fangapc.lean`
- `ClusterFan.Uniform_first_level`, proof in `Library/Uniform/AllLevels.lean`
- `ClusterFan.Uniform_higher_levels`, proof in `Library/Uniform/AllLevels.lean`

Note: Solution.Theorem_GeoA is the whole theorem, for all m >= 1 and for all cones of the fan. Classification has the same cases for all m >= 1, but it says "fan of the faces" and "normal fan" with the maximal cones only; it also says that the fan exists and is unique. The step from the maximal cones to all cones is in `ClusterFan/MainTheorems/AllCones.lean`. Classification_equivalences has the same result as three equivalences. The other theorems are for single cases: Proposition_9_20_b for m = 1, with the spectral radius of N; Theorem_11_35_a, Theorem_11_35_b and Theorem_11_35_c for m >= 2, n >= 3 and h > 4. Uniform_first_level (m = 1) and Uniform_higher_levels (m >= 2) are further theorems for n >= 3, with proofs that use no list of types; the case is given by m(n-2)(h-4) <= 2. In Uniform_first_level the set P is any set, so the polytopes are in Uniform_polytopes, and the statement on all convex functions is in Uniform_rigidity_first.

Reader's comparison of `ClusterFan.Uniform_first_level`: **WEAKER**. For m = 1 and n >= 3 it gives some set P where the print has a convex polytope, and it does not have the sentence on all convex functions. With Uniform_polytopes and Uniform_rigidity_first it gives the printed statement for m = 1 and n >= 3. Solution.Theorem_GeoA has the whole theorem.

Reader's comparison of `ClusterFan.Uniform_higher_levels`: **FAITHFUL**. For m >= 2 and n >= 3. The case is given by the inequality and not by the type A_3. It adds the uniqueness of the fan and excludes all sets.

Reader's comparison of `ClusterFan.Solution.Theorem_GeoA`: **MATCH**. Two AI readers of two model families compared the statement with the printed text; `READERS.md` has the reports.

Hypotheses: no published theorem is assumed.

<a id="geometry-b"></a>
## Theorem B of the geometry paper

Printed text (label `main:homeo`):

> Let $W$ be a finite irreducible reflection group. Each point of $\VC$ lies in a cone of $\Fan(W)$ that belongs to two clusters and an element of $W$. If we forget the element of $W$ and keep the coordinates in the cone, we get a homeomorphism from $\VC^{\mathrm{reg}}/W$ onto the cluster stability space of $W$.

Status: formal proof.

Lean:

- `ClusterFan.Solution.Theorem_GeoB`, the whole theorem in one statement (`ClusterFan.Challenge.Theorem_GeoB`, in `ClusterFan/Challenge.lean`), proof in `ClusterFan/MainTheorems/Homeomorphism.lean`
- `ClusterFan.Theorem_10_5`, proof in `Library/Steps/Join68.lean`

Note: see Theorem 8.2 of this paper.

Reader's comparison of `ClusterFan.Solution.Theorem_GeoB`: **MATCH**. Two AI readers of two model families compared the statement with the printed text; `READERS.md` has the reports.

Hypotheses: no published theorem is assumed.

<a id="geometry-c"></a>
## Theorem C of the geometry paper

Printed text (label `main:hol`):

> For every finite irreducible reflection group $W$, the cluster stability space of $W$ and $\VC^{\mathrm{reg}}/W$ are isomorphic as complex manifolds.

Status: formal proof.

Lean:

- `ClusterFan.Solution.Theorem_GeoC`, the whole theorem in one statement (`ClusterFan.Challenge.Theorem_GeoC`, in `ClusterFan/Challenge.lean`), proof in `ClusterFan/MainTheorems/ComplexStructure.lean`
- `ClusterFan.Theorem_10_9_a`, proof in `Library/Steps/Holall.lean`
- `ClusterFan.Theorem_10_9_b`, proof in `Library/Steps/Fliso3.lean`
- `ClusterFan.Theorem_10_9_c`, proof in `Library/Steps/Clmfd.lean`
- `ClusterFan.Theorem_10_9_d`, proof in `Library/Steps/Clsol.lean`
- `ClusterFan.Theorem_10_9_e`, proof in `Library/Steps/Brchart.lean`

Note: see Theorem 8.7 of this paper.

Reader's comparison of `ClusterFan.Solution.Theorem_GeoC`: **MATCH**. Two AI readers of two model families compared the statement with the printed text; `READERS.md` has the reports.

Hypotheses: no published theorem is assumed.

<a id="geometry-2-1"></a>
## Lemma 2.1 of the geometry paper (Lemma 2.1 of the fan paper)

Printed text (label `lem:N`):

> Let $x$ and $y$ be places.
> \begin{enumerate}
> \item If $0\le t_x-t_y\le h-1$, then $\ip{d_x}{l_y}\ge0$. If $t_x=t_y$, then $\ip{d_x}{l_y}=\delta_{xy}$.
> \item $d_{x[1]}=-d_x$, $l_{x[1]}=-l_x$, $d_{x^+}=\gamma d_x$, $l_{x^+}=\gamma l_x$, $d_{\sh x}=-\gamma d_x$ and $l_{\sh x}=-\gamma l_x$. If $1\le t_y-t_x\le h$, then $\ip{d_x}{l_y}\le0$.
> \item $\ip{d_x}{l_y}=0$ if $t_y-t_x=1$, if $t_x-t_y=h-1$, and if $t_y-t_x=h+1$.
> \item $d_x=l_x-l_{x^+}=(1-\gamma)l_x$, and $\ip{d_x}{l_y}=-\ip{d_y}{l_{x^+}}$. In particular $\ip{d_x}{l_{y^+}}=-\delta_{xy}$ if $t_x=t_y$.
> \item For $x=(t,i)$ we have $d_{x^+}+d_x=\sum_{j\in I_{t+1}}\Gamma_{ij}d_{(t+1,j)}$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_2_1`, proof in `Library/Steps/Fanplace.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-2"></a>
## Definition 2.2 of the geometry paper (Definition 2.2 of the fan paper)

Printed text (label `def:frame`):

> For $s\in\Z$, \emph{frame $s$} is the simple system $\{F_s\alpha_i:i\in I\}$. The \emph{coordinates} of $v\in V$ in frame $s$ are the numbers $\ip v{F_s\omega_i}$. We write $v\ge0$ in frame $s$ if all of them are $\ge0$.

Status: definition, nothing to prove.

Note: a definition; it is part of the Lean statements that use it.

<a id="geometry-2-3"></a>
## Definition 2.3 of the geometry paper (Definition 2.3 of the fan paper)

Printed text (label `def:compat`):

> Let $a\neq b$ be $m$-labels. Choose lifts $x$ of one of them and $y$ of the other with $0\le t_x-t_y\le L-1$. The $m$-labels are \emph{compatible} if $\bk yx=0$. An \emph{$m$-cluster} is a maximal set of pairwise compatible $m$-labels. For $m=1$ we say \emph{cluster}.

Status: definition, nothing to prove.

Note: a definition; it is part of the Lean statements that use it.

<a id="geometry-2-4"></a>
## Lemma 2.4 of the geometry paper (Lemma 2.6 of the fan paper)

Printed text (label `lem:tri`):

> Let $m\ge1$, and let $Z$ be a set of lifts of pairwise compatible $m$-labels, one lift for each, in a window of $L=mh+2$ consecutive times. Let $v=\sum_{z\in Z}g_zd_z$ and $a\in Z$.
> \begin{enumerate}
> \item If $g_z=0$ for all $z\in Z$ with $t_z>t_a$, then $g_a=\ip v{l_a}$.
> \item If $g_z=0$ for all $z\in Z$ with $t_z<t_a$, then $g_a=-\ip v{l_{a^+}}$.
> \end{enumerate}
> In particular the roots $d_z$, $z\in Z$, are linearly independent, and so are the vectors $l_z$, $z\in Z$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_2_6`, proof in `Library/Steps/Fanplace.lean`
- `ClusterFan.Lemma_11_3`, proof in `Library/Steps/Viii11m.lean`

Note: m = 1: Lemma_2_6; m >= 2: the last part of Lemma_11_3 (clause S113).

Hypotheses: no published theorem is assumed.

<a id="geometry-2-5"></a>
## Lemma 2.5 of the geometry paper (Lemma 2.4 of the fan paper)

Printed text (label `lem:roots`):

> For a place $x$ with $0\le t_x\le h+1$ put $\beta(x)=c_0d_x$. Then $\beta$ is a bijection from these places onto the almost positive roots, $t_x$ is the position of $\beta(x)$, and $l_x=\lambda_{\beta(x)}$. It carries compatibility to the compatibility of Fomin and Zelevinsky, and the map $x\mapsto x^+$ on the labels to the product $\tau_1\tau_0$ of their two involutions, where $\tau_0$ belongs to the class $I_0$ and $\tau_1$ to the class $I_1$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_2_4`, proof in `Library/Steps/Fanjoin.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-6"></a>
## Theorem 2.6 of the geometry paper (the cluster fan; Theorem 2.5 of the fan paper)

Printed text (label `thm:fan`):

> Let $s\in\Z$. For a set $B$ of pairwise compatible labels let $\pos_s(B)$ be the cone spanned by the roots $d_z$, for the lifts $z$ of the labels of $B$ with $s-1\le t_z\le s+h$. These cones form a complete simplicial fan in $V$, and different sets $B$ give different cones. Each cluster has $n$ labels.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_2_5`, proof in `Library/Steps/Fanrest.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-7"></a>
## Lemma 2.7 of the geometry paper (Lemma 2.7 of the fan paper)

Printed text (label `lem:mlab`):

> \begin{enumerate}
> \item For each label $a$ of $\CPF^{(m)}(W)$ there is exactly one place $x$ with $t_x=p(a)$ and $l_x=\varepsilon(a)\lambda_a$, and $c_0d_x$ is $1$ or $-1$ times the root of $a$. The map $a\mapsto x$ is a bijection onto the places at the times $0,\dots,mh+1$, and so onto the $m$-labels. Two different labels are compatible if and only if their $m$-labels are compatible.
> \item Each set of pairwise compatible $m$-labels is contained in an $m$-cluster, and each $m$-cluster has $n$ elements. In particular, if $0\le t_y\le t_x\le mh+1$ and $\bk yx=0$, then one $m$-cluster contains the $m$-labels of $x$ and $y$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_3`, proof in `Library/Steps/Viii11m.lean`
- `ClusterFan.Lemma_2_4`, proof in `Library/Steps/Fanjoin.lean`
- `ClusterFan.Theorem_2_5`, proof in `Library/Steps/Fanrest.lean`
- `ClusterFan.Cut_spaces_m`, proof in `Library/Steps/Mlweak.lean`

Note: m >= 2: Lemma_11_3; m = 1: Lemma_2_4 and Theorem_2_5, and clause LIFTS of Cut_spaces_m for the two readings of a cluster.

Reader's comparison of `ClusterFan.Cut_spaces_m`: **SAME**. Clause LIFTS says only this. Parts (1) and (2) of the lemma are not in this Lean theorem.

Hypotheses: no published theorem is assumed.

<a id="geometry-2-8"></a>
## Lemma 2.8 of the geometry paper (Lemma 5.1 of the fan paper)

Printed text (label `lem:cpf`):

> \begin{enumerate}
> \item $[C,g]_s=[C,gC_s]_{s+1}$. So the set $\{[C,g]_s:C,g\}$ does not depend on $s$.
> \item For a label $a$ with the place $x$ of Lemma 2.7 map the vertex $(a,y)$ to $[x;\varepsilon(a)y]$. This is a bijection from the vertices of $\CPF^{(m)}(W)$ onto the classes, and it carries the facets to the sets $[C,g]_0$. The vectors (2.5) are
> \begin{equation}
> \rho_1([x;y])=\zeta^{mt_x}y,\qquad\rho_2([x;y])=\zeta^{mt_x+1}y .
> \end{equation}
> \item Let $m=1$. Then $[C,g]_s=[C',g']_s$ only if $C=C'$ and $g=g'$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_5_1_a`, proof in `Library/Steps/Fanpairs.lean`
- `ClusterFan.Lemma_5_1_b`, proof in `Library/Steps/Fanjoin.lean`
- `ClusterFan.Lemma_11_4`, proof in `Library/Steps/Viii11m.lean`

Note: m = 1: Lemma_5_1_a and Lemma_5_1_b; m >= 2: Lemma_11_4.

Hypotheses: no published theorem is assumed.

<a id="geometry-2-9"></a>
## Definition 2.9 of the geometry paper (Definition 5.4 of the fan paper)

Printed text (label `def:mlinked`):

> Let $v$ and $v'$ be vertices of $\CPF^{(m)}(W)$. Let $x$ be a lift of the $m$-label of $v$, and let $x'$ be the lift of the $m$-label of $v'$ with $0\le t_{x'}-t_x\le L-1$. The ordered pair $(v,v')$ is \emph{linked} if there is $g\in W$ with $v=[x;gl_x]$ and $v'=[x';gl_{x'}]$, and if $t_{x'}-t_x\le h$ or $\bk x{x'}=0$. An ordered pair $(A,A')$ of facets is \emph{linked} if all pairs $(v,v')$ with $v\in A$ and $v'\in A'$ are linked.

Status: definition, nothing to prove.

Lean, theorems that belong to this definition:

- `ClusterFan.Definition_11_5_a`, proof in `Library/Steps/Viii11m.lean`
- `ClusterFan.Definition_11_5_b`, proof in `Library/Steps/Viii11c.lean`
- `ClusterFan.Definition_11_5_c`, proof in `Library/Steps/Viii11j.lean`

<a id="geometry-2-10"></a>
## Lemma 2.10 of the geometry paper (Lemma 5.2 of the fan paper)

Printed text (label `lem:linked`):

> Let $v=[x;y]$ and $v'=[b;y']$ be vertices of $\CPF(W)$, with places $x$ and $b$ such that $-1\le t_b-t_x\le h+1$. The pair $(v,v')$ is linked if and only if there is $g\in W$ with $y=gl_x$ and $y'=gl_b$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_5_2`, proof in `Library/Steps/Fanlink.lean`

Note: the Lean statement compares the condition without places with the condition with places.

Hypotheses: no published theorem is assumed.

<a id="geometry-2-11"></a>
## Definition 2.11 of the geometry paper (Definition 5.5 of the fan paper)

Printed text (label `def:mfan`):

> For a linked pair $(A,A')$ of facets of $\CPF^{(m)}(W)$ let $\tau(A,A')$ be the cone spanned by the vectors $\rho_1(v)$, $v\in A$, and $\rho_2(v')$, $v'\in A'$. Let $\Fan_m$ be the set of all cones $\tau(A,A')$ and of all their faces.

Status: definition, nothing to prove.

Lean, theorems that belong to this definition:

- `ClusterFan.Definition_11_18`, proof in `Library/Steps/Viii11m.lean`

Note: a definition. Definition_11_18 has the fan of the linked pairs for m >= 2. For m = 1 the cones of the linked pairs of facets are in Linked_pairs, and Theorem_B_c compares the linked pairs with the relation that the Lean fan uses.

<a id="geometry-2-12"></a>
## Lemma 2.12 of the geometry paper (Lemma 5.14 of the fan paper)

Printed text (label `lem:mRS`):

> Let $m\ge1$.
> \begin{enumerate}
> \item The maps (2.7) are well defined automorphisms of the complex $\CPF^{(m)}(W)$ and commute with $W$. We have $S_1^2=S_2^2=1$, $S_2=R^{-1}S_1$, $S_1RS_1=R^{-1}$ and $R^{mh+2}=1$. For $m=1$ the order of $R$ is $h+2$, and $R$ and $S_1$ generate a dihedral group of order $2(h+2)$.
> \item For all vertices $v$,
> \begin{gather}
> \zeta\rho_1(v)=\rho_2(v),\qquad\zeta\rho_2(v)=\rho_1(Rv),\\
> \overline{\rho_1(v)}=\rho_1(S_1v),\qquad\overline{\rho_2(v)}=\rho_2(S_2v).
> \end{gather}
> \item Let the pair $(v,v')$ of vertices be linked. Then the pairs $(wv,wv')$, $w\in W$, the pair $(Rv',v)$ and the pair $(S_1v,S_2v')$ are linked.
> \item The maps $z\mapsto wz$, $w\in W$, $z\mapsto\zeta z$ and $z\mapsto\overline z$ permute the cones $\tau(A,A')$. We have $\zeta\,\tau(A,A')=\tau(RA',A)$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_5_8_a`, proof in `Library/Steps/Viii1step.lean`
- `ClusterFan.Lemma_5_8_b`, proof in `Library/Steps/Fanrs.lean`
- `ClusterFan.Lemma_5_8_c`, proof in `Library/Steps/Rem8.lean`
- `ClusterFan.Theorem_B_d`, proof in `Library/Steps/Fanzeta.lean`
- `ClusterFan.Linked_pairs`, proof in `Library/Steps/Linkone.lean`
- `ClusterFan.Lemma_11_19`, proof in `Library/Steps/Viii11m.lean`

Note: m = 1: part (1) is Lemma_5_8_a, Lemma_5_8_b and Lemma_5_8_c; part (2) is in Theorem_B_d; parts (3) and (4) are Linked_pairs. m >= 2: all four parts are Lemma_11_19.

Reader's comparison of `ClusterFan.Linked_pairs`: **FAITHFUL ON ITS SCOPE**. The scope is m = 1, parts (3) and (4). The print has each m >= 1, and also the parts (1) and (2); other theorems of this entry have them. For m = 1, Definition 5.4 of the fan paper has one more condition (a bracket is 0 if the times differ by h + 1); by a hand check it is always true, and this is not a clause in Lean.

Hypotheses: no published theorem is assumed.

<a id="geometry-2-13"></a>
## Theorem 2.13 of the geometry paper (Theorem B of the fan paper)

Printed text (label `thm:B`):

> Let $W$ be a finite irreducible reflection group of rank $n$.
> \begin{enumerate}
> \item $\Fan$ is a complete simplicial fan in $\VC\cong\R^{2n}$, with $|W|\Cat(W)^2$ maximal cones, where $\Cat(W)$ is the number of clusters. The vectors $\rho_1(v)$ and $\rho_2(v)$ span pairwise different rays, and each of these rays is a cone of $\Fan$.
> \item Let $A$ be a set of vertices of $\CPF(W)$. For $\nu=1$ and for $\nu=2$, the vectors $\rho_\nu(v)$, $v\in A$, span a cone of $\Fan$ if and only if $A$ is a face of $\CPF(W)$.
> \item $\Fan$ is invariant under the maps $z\mapsto wz$, $w\in W$, under $z\mapsto\zeta z$ and under $z\mapsto\overline z$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_B_a`, proof in `Library/Steps/Fancount.lean`
- `ClusterFan.Theorem_B_b`, proof in `Library/Steps/Fanpairs.lean`
- `ClusterFan.Theorem_B_c`, proof in `Library/Steps/Fanlink.lean`
- `ClusterFan.Theorem_B_d`, proof in `Library/Steps/Fanzeta.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-14"></a>
## Theorem 2.14 of the geometry paper (Theorem 6.1 of the fan paper)

Printed text (label `thm:fussfan`):

> Let $W$ be a finite irreducible reflection group of rank $n\ge1$, with either colouring, and let $m\ge2$. There is a complete simplicial fan $\Fan_m$ in $\VC\cong\R^{2n}$ with the following properties.
> \begin{enumerate}
> \item The vectors $\rho_1(v)$ and $\rho_2(v)$, for the vertices $v$ of $\CPF^{(m)}(W)$, span pairwise different rays, and these are the rays of $\Fan_m$.
> \item For $\nu=1$ and for $\nu=2$, and for each set $A$ of vertices of $\CPF^{(m)}(W)$, the vectors $\rho_\nu(v)$, $v\in A$, span a cone of $\Fan_m$ if and only if $A$ is a face of $\CPF^{(m)}(W)$.
> \item $\Fan_m$ is invariant under the maps $z\mapsto wz$, $w\in W$, under $z\mapsto\zeta z$ and under $z\mapsto\overline z$.
> \item Each maximal cone of $\Fan_m$ that contains the point $\sum_{i\in I}\omega_i$ has the rays of all $\omega_i$, $i\in I$, among its rays. Each of its rays is spanned by one of the vectors $\omega_i$, $\zeta\omega_i$ and $\zeta^{-1}\omega_i$, $i\in I$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_11_1`, proof in `Library/Steps/Viii11j.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-15"></a>
## Corollary 2.15 of the geometry paper (Corollary 5.13 of the fan paper)

Printed text (label `lem:real`):

> Let $m=1$, and let $p=\sum_{k\in I}c_k\omega_k$ with $c_k>0$ for all $k$. The maximal cones that contain $p$ are the $2^n$ cones spanned by the vectors $\omega_k$ and $\zeta^{\epsilon_k}\omega_k$, $k\in I$, with $\epsilon_k\in\{1,-1\}$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_5_7`, proof in `Library/Steps/Fanreal.lean`
- `ClusterFan.Star_one`, proof in `Library/Steps/Fancomp.lean`

Reader's comparison of `ClusterFan.Star_one`: **SAME**. (a), (b) and (c) together give exactly the 2^n cones.

Hypotheses: no published theorem is assumed.

<a id="geometry-2-16"></a>
## Theorem 2.16 of the geometry paper (sign law; Theorem 4.11 of the fan paper)

Printed text (label `wph:thm`):

> Let $m\ge1$, let $C$ and $D$ be $m$-clusters that satisfy (2.14), and let $\theta$ and $\tau$ be real numbers with
> \[
> \theta>0,\qquad\theta+\tau>0,\qquad(h+1)\theta+\tau<\pi .
> \]
> Then the determinant
> \[
> \det\bigl(\sin(\theta E_{ab}+\tau)\,G_{ab}\bigr)_{a\in C,\,b\in D}
> \]
> is not zero and has the sign of $\det(G_{ab})$. For $m=1$ the last two conditions are sharp in the following sense. For every $W$ there is a pair $(C,D)$ of clusters for which the determinant is $0$ for all real $\theta$ and $\tau$ with $\theta+\tau=0$, and there is a pair $(C,D)$ for which it is $0$ for all real $\theta$ and $\tau$ with $(h+1)\theta+\tau=\pi$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_4_17`, proof in `Library/Steps/Phaselaw.lean`
- `ClusterFan.Phase_law_m`, proof in `Library/Steps/FanPhaseB.lean`
- `ClusterFan.Theorem_11_16`, proof in `Library/Steps/Viii11m.lean`

Note: m = 1 and the two sharp cases: Theorem_4_17; m >= 2: Phase_law_m.

Reader's comparison of `ClusterFan.Phase_law_m`: **SAME**. Nonzero and sign, same three conditions. m = 1 and the two sharp cases are not in this Lean theorem, so alone it is weaker than the printed theorem.

Hypotheses: no published theorem is assumed.

<a id="geometry-2-17"></a>
## Corollary 2.17 of the geometry paper (Corollary 3.12 of the fan paper)

Printed text (label `cor:GK`):

> Let $m=1$. Then $G(z)K(z^{-1})=1$. In particular $\det(G_{ab})\ne0$, and $\det G(z)=\det(G_{ab})\,z^e$ for an integer $e$.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_3_11_a`, proof in `Library/Steps/Fantwo.lean`
- `ClusterFan.Corollary_3_11_b`, proof in `Library/Steps/Fandet.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-18"></a>
## Lemma 2.18 of the geometry paper (exchange relation; Lemma 2.8 of the fan paper)

Printed text (label `lem:next`):

> Let $m\ge1$, and let $N$ be a set of $n-1$ pairwise compatible $m$-labels. A \emph{complement} of $N$ is a place $b$ such that $N$ and the $m$-label of $b$ form an $m$-cluster. For each complement $b$, at the time $T$, there are a complement $b_1$ at a time $T_1$ with $T+2\le T_1\le T+h$ and numbers $c_e\ge0$ with
> \begin{equation}
> d_b+d_{b_1}=\sum_{e\in N,\,T<t_e<T_1}c_ed_e .
> \end{equation}
> We have $\bk b{b_1}=-1$, and no complement other than $b$ and $b_1$ has a time in $[T,T_1]$. The map $b\mapsto b_1$ is a bijection of the set of all complements.

Status: formal proof.

Lean:

- `ClusterFan.Exchange_lemma`, proof in `Library/Steps/Fanexch.lean`

Note: all m >= 1.

Hypotheses: no published theorem is assumed.

<a id="geometry-2-19"></a>
## Lemma 2.19 of the geometry paper (Lemma 3.14 of the fan paper)

Printed text (label `lem:expflip`):

> Let $D=E\cup\{x\}$ and $D'=E\cup\{x'\}$ differ by a flip, and choose lifts with $t_x\le t_{x'}<t_x+h+2$. Then $2\le t_{x'}-t_x\le h$, and there are numbers $m_e\ge0$ with
> \[
> d_x+d_{x'}=\sum_em_ed_e ,
> \]
> where $e$ runs over the lifts of $E$ with $t_x<t_e<t_{x'}$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_3_12_a`, proof in `Library/Steps/Viii1step.lean`
- `ClusterFan.Lemma_3_12_b`, proof in `Library/Steps/Fanflip.lean`
- `ClusterFan.Lemma_10_1_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Lemma_10_1_b`, proof in `Library/Steps/Viii10a.lean`
- `ClusterFan.Lemma_10_1_c`, proof in `Library/Steps/Viii10b.lean`
- `ClusterFan.Lemma_10_1_d`, proof in `Library/Steps/Fliso6.lean`
- `ClusterFan.Exchange_lemma`, proof in `Library/Steps/Fanexch.lean`

Note: the coefficient -1 and the signs m_e >= 0 are in Lemma_10_1_a, Lemma_10_1_b, Lemma_10_1_c and Lemma_10_1_d and in Exchange_lemma.

Hypotheses: no published theorem is assumed.

<a id="geometry-2-20"></a>
## Proposition 2.20 of the geometry paper (Proposition 3.15 of the fan paper)

Printed text (label `prop:flip`):

> In the situation of Lemma 2.19, one of the following equations holds in $\cH$:
> \[
> \wt x+\wt{x'}=\sum_em_e\wt e\qquad\text{or}\qquad\wt{x'}+\wt{\sh x}=\sum_em'_e\wt e .
> \]
> Here the $m_e$ are those of Lemma 2.19, and $d_{x'}+d_{\sh x}=\sum_em'_ed_e$ is the equation of Lemma 2.19 for the lifts $x'$ and $\sh x$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_3_13`, proof in `Library/Steps/Viii1step.lean`
- `ClusterFan.Lemma_10_1_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Lemma_10_1_b`, proof in `Library/Steps/Viii10a.lean`
- `ClusterFan.Lemma_10_1_c`, proof in `Library/Steps/Viii10b.lean`
- `ClusterFan.Lemma_10_1_d`, proof in `Library/Steps/Fliso6.lean`

Note: the coefficient -1 and the signs are in Lemma_10_1_a, Lemma_10_1_b, Lemma_10_1_c and Lemma_10_1_d.

Hypotheses: no published theorem is assumed.

<a id="geometry-2-21"></a>
## Lemma 2.21 of the geometry paper (Lemma 4.9 of the fan paper)

Printed text (label `lem:perron`):

> $\phi=\pi/h$, and $\rho_{i^*}=\rho_i$ for all $i\in I$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_4_10`, proof in `Library/Steps/Fanperron.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-22"></a>
## Lemma 2.22 of the geometry paper (Lemma 3.1 of the fan paper)

Printed text (label `lem:walk`):

> Let $s\le q\le s+h+2$, and let $a\in C$ be a lift with $s\le t_a\le s+h+1$. Then
> \[
> C_{q-1}C_{q-2}\cdots C_s\,l_a=\begin{cases}l_a&\text{if }q\le t_a,\\ \gamma l_a&\text{if }q>t_a .\end{cases}
> \]
> Hence $C_{s+h+1}\cdots C_{s+1}C_s=\gamma$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_3_1`, proof in `Library/Steps/Viii1step.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-23"></a>
## Proposition 2.23 of the geometry paper (truncation; Proposition 3.4 of the fan paper)

Printed text (label `prop:trunc`):

> Let $b=(T,j)$ and $y=(s,i)$ be places with $-1\le T-s\le h-1$, and let $d_b=\sum_aG_{ab}d_a$ over the lifts $a$ of $C$ in $[T-h,T+1]$. Then
> \[
> P=\sum_{t_a\ge s}G_{ab}\ip{d_a}{l_y}\ge0,\qquad Q=\sum_{t_a<s}G_{ab}\ip{d_a}{l_y}\ge0,\qquad P+Q=\ip{d_b}{l_y}.
> \]
> If $Q=0$, there is $g\in W$ with $g\,l_b=l_b$ and $g\,C_{T-h}\cdots C_{s-1}l_y=l_y$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_3_4`, proof in `Library/Steps/Fantrunc.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-24"></a>
## Theorem 2.24 of the geometry paper (Theorem 3.6 of the fan paper)

Printed text (label `thm:sheet`):

> Let $C$ and $D$ be clusters and $s\in\Z$. There is exactly one element $r_s(C,D)\in W$ such that
> \[
> r_s(C,D)\,l_b=y^s_C(b)\qquad\text{for all lifts $b$ of $D$ in $[s,s+h+1]$.}
> \]

Status: formal proof.

Lean:

- `ClusterFan.Theorem_3_6_a`, proof in `Library/Steps/Fantrans.lean`
- `ClusterFan.Theorem_3_6_b`, proof in `Library/Steps/Fantwo.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-25"></a>
## Lemma 2.25 of the geometry paper (Lemma 3.8 of the fan paper)

Printed text (label `lem:r`):

> Let $r_s=r_s(C,D)$.
> \begin{enumerate}
> \item $r_s$ fixes $l_a$ for each lift $a\in C$ with $t_a=s$.
> \item $r_{s+1}=C_s\,r_s\,D_s$.
> \item For a lift $a\in C$ in $[s,s+h+1]$, $r_s^{-1}l_a=D_sD_{s+1}\cdots D_{t_a-1}l_a$. This vector depends only on $a$, $D$ and $s$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_3_8`, proof in `Library/Steps/Fantwo.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-26"></a>
## Proposition 2.26 of the geometry paper (Proposition 5.7 of the fan paper)

Printed text (label `prop:pairs`):

> Let $C$ and $D$ be clusters, $g,g'\in W$ and $s\in\Z$. All pairs $(v,v')$ with $v\in[C,g]_s$ and $v'\in[D,g']_s$ are linked if and only if $g'=g\,r_s(C,D)$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_5_3`, proof in `Library/Steps/Fanpairs.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-27"></a>
## Lemma 2.27 of the geometry paper (Lemma 5.6 of the fan paper)

Printed text (label `lem:mlink`):

> Let $m\ge2$. Let $A$ be a facet over $C$ with the vectors $y_a$ and the elements $f_s$, and let $A'$ be a facet over $D$ with the vectors $y'_b$. The pair $(A,A')$ is linked if and only if the following two conditions hold.
> \begin{enumerate}
> \item $\bk ab=0$ for all lifts $a\in C$ and $b\in D$ with $h+1\le t_b-t_a\le L-1$, that is, $C$ and $D$ satisfy (2.14).
> \item $y'_b=f_{t_b-L+1}l_b$ for all lifts $b$ of $D$.
> \end{enumerate}
> If $(A,A')$ is linked, then for all lifts $a\in C$ and $b\in D$
> \begin{align}
> \ip{y_a}{y'_b}&=\ip{l_a}{l_b}&&\text{if }0\le t_b-t_a\le L-1,\\
> \ip{y_a}{y'_b}&=\ip{l_a}{l_b}-\bk ba&&\text{if }1\le t_a-t_b\le L.
> \end{align}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_6`, proof in `Library/Steps/Viii11m.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-28"></a>
## Proposition 2.28 of the geometry paper (Proposition 5.9 of the fan paper)

Printed text (label `prop:walls`):

> Let $B$ be the set of $2n-1$ vertices of the two copies that belongs to a wall of a maximal cone. There are exactly two maximal cones whose sets of vertices contain $B$. They lie on opposite sides of the hyperplane that the wall spans.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_5_5`, proof in `Library/Steps/Fanpairs.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-29"></a>
## Example 2.29 of the geometry paper (rank one; Example 13.1 of the fan paper)

Printed text (label `ex:A1`):

> Let $W$ be of type $A_1$ with $I=I_0$. Then $h=2$, $L=4$ and $\zeta=e^{\pi\ii/4}$. The places are at the even times, and there are two labels, with the lifts $(0,1)$ and $(2,1)$ in $[0,3]$ and the almost positive roots $-\alpha_1$ and $\alpha_1$. Each of them is a cluster. With $\omega=\omega_1$, the rays of the first copy are $\pm\omega$ and $\pm\ii\omega$, and the rays of the second copy are $\pm\zeta\omega$ and $\pm\zeta^{3}\omega$. The fan has the eight sectors between neighbouring rays as its maximal cones (Figure 2). For $C=D$ the sectors are those spanned by $u$ and $\zeta u$, and for $C\neq D$ the matrix $(G_{ab})$ is $(-1)$ with $E=3$, and the sectors are those spanned by $u$ and $-\zeta^3u=\zeta^{-1}u$.

Status: formal proof.

Lean:

- `ClusterFan.Example_8_1_a`, proof in `Library/Steps/Fanex.lean`
- `ClusterFan.Example_8_1_b`, proof in `Library/Steps/Fanexb.lean`
- `ClusterFan.Example_8_1_c`, proof in `Library/Steps/Fandet.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-2-30"></a>
## Lemma 2.30 of the geometry paper

Printed text (label `lem:neglink`):

> Let $i\in I$, $J=I\setminus\{i\}$ and $v_i=(-\alpha_i,\lambda_{-\alpha_i})$, a vertex of $\CPF(W)$. Let $p$ be the orthogonal projection of $V$ onto $V_J$.
> \begin{enumerate}
> \item The sets $C\setminus\{-\alpha_i\}$, for the clusters $C$ of $W$ that contain $-\alpha_i$, are the unions of one cluster of each irreducible component of $W_J$.
> \item The map $p$ commutes with $W_J$, and $p(\lambda_{-\alpha_i})=0$. For an almost positive root $b$ of an irreducible component $W_k$ of $W_J$, the vector $p(\lambda_b)$ lies in the span of the roots of $W_k$, and it is the vector $\lambda_b$ of the group $W_k$.
> \item The map $(b,g\lambda_b)\mapsto(b,g\,p(\lambda_b))$, for $g\in W_J$ and the almost positive roots $b$ of $W_J$, is an isomorphism from the link of $v_i$ in $\CPF(W)$ onto $\CPF(W_J)$. It commutes with $W_J$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Negative_simple_link`, proof in `Library/Steps/Geoneglink.lean`
- `ClusterFan.Negative_simple_link_data`, proof in `Library/Steps/Geoneglink.lean`

Note: all three parts: Negative_simple_link, which takes the irreducible components of W_J as data; Negative_simple_link_data says that these data exist. The formal proof of Theorem 7.2 (Theorem_8_6) does not use this lemma.

Reader's comparison of `ClusterFan.Negative_simple_link`: **FAITHFUL**. Lean builds CPF(W) from a vector x_b and not from the printed vector of the root b; by a hand check of the reader one group element carries one to the other, so the complex is the same.

Hypotheses: no published theorem is assumed.

<a id="geometry-2-31"></a>
## Lemma 2.31 of the geometry paper (Lemma 7.1 of the fan paper)

Printed text (label `lem:fixfan`):

> Let $\Sigma$ be a complete simplicial fan in a real vector space $U$, with a chosen vector $\rho(v)$ on each ray $v$. Let $\Theta$ be a finite group of linear maps of $U$ that permutes the vectors $\rho(v)$ and the cones of $\Sigma$. For an atom $O$ put $\rho(O)=\sum_{v\in O}\rho(v)$. The cones spanned by the vectors $\rho(O)$, $O\in A$, for the faces $A$ of $\Orb_\Theta(\Sigma)$, form a complete simplicial fan in the space $U^\Theta$ of the fixed points of $\Theta$, and different faces $A$ give different cones.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_6_1`, proof in `Library/Steps/Fanfix.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-3-1"></a>
## Lemma 3.1 of the geometry paper

Printed text (label `lem:exch`):

> There are real numbers $m_e\ge0$ and $m'_e\ge0$, $e\in E$, with
> \begin{equation}
> l_x+l_{x'}=\sum_em_el_e,\qquad l_{x'}+l_{\sh x}=\sum_em'_el_e .
> \end{equation}
> The first sum is over the lifts $e$ of labels of $E$ with $t_x<t_e<t_{x'}$, and the second sum is over those with $t_{x'}<t_e<t_{\sh x}$. We put $m_e=0$ or $m'_e=0$ for a label without a lift in the interval. Then $m_em'_e=0$ for each label $e\in E$. The equations (3.2) hold also with $d$ in place of $l$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_10_1_a`, proof in `Library/Steps/Fcjoine.lean`
- `ClusterFan.Lemma_10_1_b`, proof in `Library/Steps/Viii10a.lean`
- `ClusterFan.Lemma_10_1_c`, proof in `Library/Steps/Viii10b.lean`
- `ClusterFan.Lemma_10_1_d`, proof in `Library/Steps/Fliso6.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-3-2"></a>
## Proposition 3.2 of the geometry paper

Printed text (label `prop:trop`):

> Let $C$ be a cluster.
> \begin{enumerate}
> \item The map $q_C\colon\mathcal T\to\R^C$ is a homeomorphism.
> \item For $a\in C$ and a cluster $D$, the numbers $G_{ab}$, $b\in D$, are all $\ge0$ or all $\le0$.
> \item Let $C'$ be the flip of $C$ above. For $\varphi\in\mathcal T$ and $u=q_C(\varphi)$ we have $q_{C'}(\varphi)_{x'}=-u_x$ and
> \begin{equation}
> q_{C'}(\varphi)_e=\begin{cases}u_e+m'_eu_x&\text{if }u_x\ge0,\\u_e+m_eu_x&\text{if }u_x\le0,\end{cases}\qquad e\in E .
> \end{equation}
> \item In \textup{(3)} let $\varphi\in\mathcal T_D$ and $s=t_x$. If $u_x>0$, then $r_s(C',D)=s_{d_x}r_s(C,D)$, where $s_{d_x}$ is the reflection in $d_x$. If $u_x<0$, then $r_s(C',D)=r_s(C,D)$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Proposition_10_2`, proof in `Library/Steps/Viii10a.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-3-3"></a>
## Lemma 3.3 of the geometry paper

Printed text (label `lem:matrix`):

> \begin{enumerate}
> \item The matrix $B^C$ is skew-symmetric.
> \item For the flip above, let $\varrho$ be the bijection from $C$ onto $C'$ with $\varrho(x)=x'$ that fixes $E$. Then $B^{C'}_{\varrho(a)\varrho(b)}$ is
> \begin{equation}
> \begin{cases}
> -B^C_{ab}&\text{if }x\in\{a,b\},\\
> B^C_{ab}+B^C_{ax}B^C_{xb}&\text{if }x\notin\{a,b\},\ B^C_{ax}\ge0\text{ and }B^C_{xb}\ge0,\\
> B^C_{ab}-B^C_{ax}B^C_{xb}&\text{if }x\notin\{a,b\},\ B^C_{ax}\le0\text{ and }B^C_{xb}\le0,\\
> B^C_{ab}&\text{in all other cases.}
> \end{cases}
> \end{equation}
> \item For the cluster $O$ of the negative simple roots, with the index set $I$, we have $B^O_{ik}=\Gamma_{ik}$ and $B^O_{ki}=-\Gamma_{ik}$ for $i\in I_0$ and $k\in I_1$, and all other entries are $0$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_10_3`, proof in `Library/Steps/Viii10b.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-4-1"></a>
## Theorem 4.1 of the geometry paper

Printed text (label `np:thm`):

> Let $W$ be a finite irreducible reflection group of rank $n\ge3$, with either colouring, and let $m\ge1$. If $m=1$, let $W$ have more than $10$ reflections. If $m\ge2$, let $h>4$. Then each convex function on $\VC$ that is linear on each cone of $\Fan_m$ is linear. So there is no strictly convex function on $\VC$ that is linear on each cone of $\Fan_m$, and $\Fan_m$ is neither the fan of the faces of a convex polytope nor the normal fan of a convex polytope.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_11_35_a`, proof in `Library/Steps/Fcjoinf.lean`
- `ClusterFan.Theorem_11_35_b`, proof in `Library/Steps/Fussnp.lean`
- `ClusterFan.Theorem_11_35_c`, proof in `Library/Steps/Fangapc.lean`
- `ClusterFan.Theorem_9_7_a`, proof in `Library/Steps/Fanrad.lean`
- `ClusterFan.Theorem_9_7_b`, proof in `Library/Steps/Fancor.lean`
- `ClusterFan.Uniform_rigidity_first`, proof in `Library/Uniform/Higher.lean`
- `ClusterFan.Uniform_rigidity_higher`, proof in `Library/Uniform/Higher.lean`

Note: m = 1: Theorem_9_7_a and Theorem_9_7_b; m >= 2: Theorem_11_35_a, Theorem_11_35_b and Theorem_11_35_c. Uniform_rigidity_first (m = 1) and Uniform_rigidity_higher (m >= 2) are further theorems, with proofs that use no list of types; they also say that the spectral radius of N is greater than 2.

Reader's comparison of `ClusterFan.Uniform_rigidity_first`: **STRONGER**. For m = 1. It adds the matrix N with a spectral radius greater than 2, and it excludes all sets.

Reader's comparison of `ClusterFan.Uniform_rigidity_higher`: **STRONGER**. For m >= 2. It adds the result for all pairs of angles, and the existence, the uniqueness and the symmetries of the fan.

Hypotheses: no published theorem is assumed.

<a id="geometry-4-2"></a>
## Lemma 4.2 of the geometry paper

Printed text (label `np:carrier`):

> Let $t\in\Z$ and $i\in I_{t-1}$, and put $u=l_{(t-1,i)}$ and $u'=l_{(t+1,i)}$.
> \begin{enumerate}
> \item There is exactly one pair of a set $X$ of places and a family of numbers $b_x>0$, $x\in X$, such that $u-u'=\sum_{x\in X}b_xl_x$ and the places in $X$ are lifts, at times in $[t-h,t+1]$, of different and pairwise compatible labels in the sense of Definition 2.3 for $m=1$.
> \item For $x\in X$ put $k_x=t-t_x$. Then $1\le k_x\le h-1$. There is an involution $x\mapsto x'$ of $X$ with $k_{x'}=h-k_x$ and $b_{x'}=b_x$. If $a\in X$ has the latest time in $X$, then $b_a=-\ip{d_{(t+1,i)}}{d_a}$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_36`, proof in `Library/Steps/Fussarm.lean`
- `ClusterFan.Lemma_9_8`, proof in `Library/Steps/Sec9x.lean`

Note: m = 1: Lemma_9_8; m >= 2: Lemma_11_36.

Hypotheses: no published theorem is assumed.

<a id="geometry-4-3"></a>
## Lemma 4.3 of the geometry paper

Printed text (label `np:rel`):

> Let $t$, $i$, $u$, $u'$ and $X$ be as in Lemma 4.2. Then
> \begin{equation}
> \zeta^{m(t-1)+1}u+\zeta^{m(t+1)+1}u'=\sum_{j\in I_t}p_{ij}\,\zeta^{mt+1}l_{(t,j)}+\sum_{x\in X}q_x\,\zeta^{mt_x}l_x .
> \end{equation}
> We have $p_{ij}\ge0$, and $p_{ij}>0$ if $i$ and $j$ are joined by an edge. If $k_x=h/2$ for all $x\in X$, then $p_{ij}=\cos\theta\;\Gamma_{ij}$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_37`, proof in `Library/Steps/Fussarm.lean`
- `ClusterFan.Lemma_9_8`, proof in `Library/Steps/Sec9x.lean`

Note: m = 1: Lemma_9_8 (3); m >= 2: Lemma_11_37.

Hypotheses: no published theorem is assumed.

<a id="geometry-4-4"></a>
## Lemma 4.4 of the geometry paper

Printed text (label `np:ineq`):

> Let $f$ be a convex function on $\VC$ that is linear on each cone of $\Fan_m$ and invariant under $W$ and under $z\mapsto\zeta z$. Put $f_i=f(\omega_i)$. Then $f_i\ge0$ and $\sum_jN_{ij}f_j\le2f_i$ for all $i\in I$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_38`, proof in `Library/Steps/Fussarm.lean`
- `ClusterFan.Lemma_9_9`, proof in `Library/Steps/Sec9x.lean`

Note: m = 1: Lemma_9_9; m >= 2: Lemma_11_38.

Hypotheses: no published theorem is assumed.

<a id="geometry-4-5"></a>
## Lemma 4.5 of the geometry paper

Printed text (label `np:perron`):

> Let $i\in I$.
> \begin{enumerate}
> \item We have
> \[
> \sum_jN_{ij}\xi_j=(2-\lambda)\xi_i+\sum_{x\in X_i}q_x\xi_x\bigl(1-\cos(\theta_x-k_x\psi)\bigr)\ge(2-\lambda)\xi_i .
> \]
> \item Let $g\ge0$, and let $y_j$, $j\in I$, be real numbers with $y_j\ge\xi_j$ for all $j$, and with $y_j\ge(1+g)\xi_j$ if there is a place $(t_x,j)$ in $X_i$. Then $\sum_jN_{ij}y_j\ge(2-\lambda+2g\sin\theta\sin\psi)\,\xi_i$.
> \item Let $h$ be even, and let $\xi_j\le\xi_i$ for all $j\in I$ with $\alpha_j\in W\alpha_i$. Then $k_x=h/2$ for all $x\in X_i$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_39`, proof in `Library/Steps/Fussarm.lean`
- `ClusterFan.Lemma_9_10`, proof in `Library/Steps/Sec9x.lean`
- `ClusterFan.Perron_row`, proof in `Library/Steps/Fanmone.lean`

Note: all m >= 1: Perron_row.

Reader's comparison of `ClusterFan.Perron_row`: **SAME**. Parts (1), (2), (3). The Lean eigenvector has any eigenvalue; positivity fixes it.

Hypotheses: no published theorem is assumed.

<a id="geometry-4-6"></a>
## Lemma 4.6 of the geometry paper

Printed text (label `np:diagram`):

> Let $n\ge3$.
> \begin{enumerate}
> \item We have $\sum_j\Gamma_{ij}^2<4$ for all $i\in I$, and the label of each edge is $3$, $4$ or $5$. If a node $i$ is not big and has an edge that is not simple, then $i$ has only one neighbour, and this neighbour is big.
> \item Let $b$ be big. Then $b^*=b$, $h$ is even, and $k_x=h/2$ for all $x\in X_b$.
> \item Let $b$ be big. There is an arm $e_1,\dots,e_{r+1}$ with $e_{r+1}=b$. For each such arm, $h\ge2r+4$ and $\xi_{e_k}U_{r+1}=\xi_bU_k$ for $1\le k\le r+1$.
> \item Suppose that some node is big. Let $i$ be a node that is not big and has only simple edges. There is exactly one arm $e_1,\dots,e_{r+1}$ with a big node $e_{r+1}$ that contains $i$ among $e_1,\dots,e_r$, and $i=e_k$ for exactly one $k\le r$.
> \item Suppose that no node is big. Then all edges are simple, the diagram is a path with $n$ nodes, and $h=n+1$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_40`, proof in `Library/Steps/Fussarm.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-4-7"></a>
## Lemma 4.7 of the geometry paper

Printed text (label `np:arm`):

> Let $e_1,\dots,e_{r+1}$ be an arm. Put $l_{(s,e_0)}=0$ for all $s\in\Z$, and $a_s=l_{(s,e_1)}$ for each place $(s,e_1)$.
> \begin{enumerate}
> \item For $0\le k\le r$ we have
> \begin{align*}
> l_{(s+k,e_{k+1})}-l_{(s+k+1,e_k)}&=a_s&&\text{if }e_1\in I_s,\\
> l_{(s+1,e_{k+1})}-l_{(s,e_k)}&=a_{s+k+1}&&\text{if }e_1\in I_{s+k+1} .
> \end{align*}
> \item Let $1\le k\le r$ and $2k\le h$. For all real numbers $y_j$, $j\in I$,
> \[
> T_k\sum_jN_{e_kj}\,y_j=T_{k-1}\,y_{e_{k+1}}+T_{k+1}\,y_{e_{k-1}}+\sin\theta\;\bigl(y_{e_1}+y_{e_1^*}\bigr) ,
> \]
> where the term with $y_{e_0}$ is $0$ for $k=1$.
> \item Let $h\ge2r+4$. Let $i$ be a node that is not in the arm, let $e_{r+1}$ be the only neighbour of $i$, and let $e_r$ and $i$ be the only neighbours of $e_{r+1}$. Let the label of the edge $\{i,e_{r+1}\}$ be $4$ or $5$. Then each place in $X_i$ is of the form $(s,e_1)$ or $(s,e_1^*)$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_41`, proof in `Library/Steps/Fussarm.lean`
- `ClusterFan.Lemma_9_11`, proof in `Library/Steps/Sec9x.lean`

Note: m = 1: Lemma_9_11; m >= 2: Lemma_11_41.

Hypotheses: no published theorem is assumed.

<a id="geometry-4-8"></a>
## Lemma 4.8 of the geometry paper

Printed text (label `np:rec`):

> \begin{enumerate}
> \item We have $B_0=0$, and $B_j>0$ for $1\le j\le h/2$. For $k\ge1$,
> \[
> T_{k-1}B_{k+1}+T_{k+1}B_{k-1}+2\sin\theta\;B_1=2T_kB_k .
> \]
> \item We have $P_{h-j}=P_j$ for $0\le j\le h$ and $P_0=0$, and $P_j>0$ for $1\le j\le h-1$. If $h\ge5$, and $h\ge6$ in the case $m=1$, then for $k\ge1$
> \[
> T_{k-1}P_{k+1}+T_{k+1}P_{k-1}+2\sin\theta\;P_1>2T_kP_k .
> \]
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_42`, proof in `Library/Steps/Fussarm.lean`
- `ClusterFan.Recursions`, proof in `Library/Steps/Fanmone.lean`

Note: all m >= 1: Recursions.

Reader's comparison of `ClusterFan.Recursions`: **STRONGER**. Both parts as printed, for each integer h >= 2. Lean adds the reversed strict inequality for m = 1 and h <= 5.

Hypotheses: no published theorem is assumed.

<a id="geometry-4-9"></a>
## Lemma 4.9 of the geometry paper

Printed text (label `np:est`):

> Let $m\ge2$, $r\ge1$ and $h\ge2r+4$, and put
> \[
> \delta=\cos\psi\cos\tfrac\varphi2-\cos(\theta+\tfrac\varphi2),\qquad g=\frac{\delta}{\cos(\theta+\frac\varphi2)} .
> \]
> Here $\theta+\frac\varphi2\le\frac54\theta<\frac\pi2$ by (4.1) and (4.2).
> \begin{enumerate}
> \item $g>0$ and $\lambda\le2g\sin\theta\sin\psi$.
> \item $B_k/B_{r+1}\ge U_k/U_{r+1}$ for $1\le k\le r+1$, and $B_1/B_{r+1}\ge(1+g)\,U_1/U_{r+1}$.
> \item $\displaystyle\cos\theta\Bigl(\frac{B_r}{B_{r+1}}-\frac{U_r}{U_{r+1}}\Bigr)>\lambda$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_11_43`, proof in `Library/Steps/Fussarm.lean`

Note: m >= 2, as printed.

Hypotheses: no published theorem is assumed.

<a id="geometry-4-10"></a>
## Proposition 4.10 of the geometry paper

Printed text (label `np:vec`):

> Let $n\ge3$ and $m\ge1$. If $m=1$, let $W$ have more than $10$ reflections. If $m\ge2$, let $h>4$. There are numbers $y_i>0$, $i\in I$, with $\sum_jN_{ij}y_j\ge2y_i$ for all $i\in I$, and with $>$ for at least one $i$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_11_44`, proof in `Library/Steps/Fussarm.lean`
- `ClusterFan.Test_vector`, proof in `Library/Steps/Fanmone.lean`
- `ClusterFan.Uniform_test_vector`, proof in `Library/Uniform/Higher.lean`

Note: all m >= 1: Test_vector and Uniform_test_vector, which have the same statement. For m = 1 the proof of Test_vector uses another vector than the printed one; the proof of Uniform_test_vector uses the printed one. The two theorems are for each matrix with the defining property of N and do not say that it exists.

Reader's comparison of `ClusterFan.Test_vector`: **SAME**. Same three conditions and same conclusion. Neither text gives a formula for y in the statement.

Reader's comparison of `ClusterFan.Uniform_test_vector`: **FAITHFUL**. It is for each matrix with the defining property of N; that the matrix exists is not in it.

Hypotheses: no published theorem is assumed.

<a id="geometry-4-11"></a>
## Corollary 4.11 of the geometry paper

Printed text (label `cor:point`):

> Let $W$ and $m$ be as in Theorem 4.1. Let $P$ be a nonempty convex polytope, of any dimension, in the space of the real linear functions on $\VC$, and suppose that each cone of $\Fan_m$ is contained in a cone of the normal fan of $P$. Then $P$ is a point.

Status: formal proof.

Lean:

- `ClusterFan.Coarser_fans`, proof in `Library/Steps/Qpoint.lean`

Note: Lean has an equivalence: for a nonempty set P of linear functions the condition holds if and only if P is one point.

Hypotheses: no published theorem is assumed.

<a id="geometry-5-1-text"></a>
## Section 5.1 of the geometry paper: the facts (C1), (C2) and (C3)

This text has no number, so it is not one of the 196 statements.

Printed text:

> Let $\Sigma$ be a complete simplicial fan in a real vector space $X\ne0$, with a vector $r_v\ne0$ chosen on each ray $v$, and let $H_v>0$ be numbers. Let $f$ be the function on $X$ that is linear on each cone of $\Sigma$ and has the values $f(r_v)=H_v$. As in Section 4, $f$ is \emph{strictly convex} if $f(z+z')\le f(z)+f(z')$ for all $z$ and $z'$, with equality only if $z$ and $z'$ lie in a common cone of $\Sigma$. For a maximal cone $\tau$ let $\lambda_\tau$ be the linear function on $X$ that agrees with $f$ on $\tau$. Let $Q$ be the set of the linear functions $\lambda$ on $X$ with $\lambda(r_v)\le H_v$ for all $v$. Then $\lambda\le f$ for all $\lambda\in Q$, because each point of $X$ is a sum of vectors on the rays of one cone. As the cones cover $X$, $Q$ is bounded. So it is a convex polytope with $0$ in its interior.
> \item[(C1)] Suppose that $\lambda_\tau(r_v)<H_v$ whenever $\tau$ and $\tau'$ are maximal cones with a common wall and $v$ is the ray of $\tau'$ that is not in $\tau$. Then $f$ is strictly convex. For each wall it is enough to know this for one of the two orders of $\tau$ and $\tau'$.
> \item[(C2)] Suppose that for each $\lambda\in Q$ for which the vectors $r_v$ with $\lambda(r_v)=H_v$ span $X$, these vectors are the chosen vectors on the rays of a cone of $\Sigma$. Then $f$ is strictly convex.
> \item[(C3)] Let $f$ be strictly convex. Then $\Sigma$ is the normal fan of $Q$. The set $P=\{z:f(z)\le1\}$ is a convex polytope with $0$ in its interior, its vertices are the points $H_v^{-1}r_v$, and $\Sigma$ is the fan of its faces.

Status: formal proof.

Lean:

- `ClusterFan.Support_function`, the setting: the function `f` exists and is unique, proof in `Library/Steps/Geoconv.lean`
- `ClusterFan.Support_polytope`, the sentences before (C1): `λ ≤ f` for all `λ` in `Q`, and `Q` is a convex polytope with `0` in its interior, proof in `Library/Steps/Geoqpoly.lean`
- `ClusterFan.Convexity_C1`, (C1), first sentence, proof in `Library/Steps/Geoconv.lean`
- `ClusterFan.Convexity_C1_one_order`, (C1), last sentence, proof in `Library/Steps/Geoconv.lean`
- `ClusterFan.Wall_orders`, the step behind the last sentence of (C1), proof in `Library/Steps/Geoconv.lean`
- `ClusterFan.Convexity_C2`, (C2), proof in `Library/Steps/Geoconv.lean`
- `ClusterFan.Normal_fan_C3`, (C3), proof in `Library/Steps/Geoconv.lean`
- `ClusterFan.Convexity_C1_printed`, (C1), first sentence, a second proof, which follows the print, proof in `Library/Steps/Wallwalk.lean`
- `ClusterFan.Convexity_C1_one_order_printed`, (C1), last sentence, a second proof, which follows the print, proof in `Library/Steps/Wallwalk.lean`

Reader's comparison: **FAITHFUL** for the setting, (C1) and (C2). For (C3) **FAITHFUL ON ITS SCOPE**: Lean assumes that the space `X` is not zero. The printed text that the reader saw did not say this, and for `X = 0` its list of the vertices was false; the present text, above, has the condition `X ≠ 0`. The Lean theorems for the other facts also hold for `X = 0`.

Reader's comparison of `ClusterFan.Convexity_C1_printed`: **STRONGER**. The first sentence of (C1). Lean does not assume that the space `X` is not zero; for `X = 0` the statement is trivially true.

Reader's comparison of `ClusterFan.Convexity_C1_one_order_printed`: **STRONGER**. The last sentence of (C1). The same difference.

Hypotheses: no published theorem is assumed.

<a id="geometry-5-1"></a>
## Proposition 5.1 of the geometry paper

Printed text (label `prop:rankone`):

> Let $W$ be of type $A_1$, and let $m\ge1$. The $4m+4$ vectors $\zeta^k\omega_1$, $0\le k<4m+4$, are different, and $\Fan_m$ is the fan of the faces of the regular polygon with these vertices.

Status: formal proof.

Lean:

- `ClusterFan.Rank_one_weight`, proof in `Library/Steps/Georankone.lean`
- `ClusterFan.Rank_one_polytopal`, proof in `Library/Steps/Fussa1poly.lean`

Note: Rank_one_weight has the printed vectors, with the fundamental weight omega_1. In Rank_one_polytopal the vector is some nonzero vector of V; this theorem also has the fan of the linked pairs for m >= 2.

Reader's comparison of `ClusterFan.Rank_one_weight`: **FAITHFUL**. In a search for the normalization of the roots this reader also saw one line of the printed proof; it did not use it for the verdict.

Hypotheses: no published theorem is assumed.

<a id="geometry-5-2"></a>
## Theorem 5.2 of the geometry paper

Printed text (label `prop:dihpoly`):

> Let $W$ be of type $I_2(h)$ with $h\ge3$, with either colouring, and let $m\ge1$. Let $P\subset\VC$ be the convex hull of the vectors $\rho_1(v)$ and $\rho_2(v)$ for all vertices $v$ of $\CPF^{(m)}(W)$. There is a strictly convex function $f$ on $\VC$ that is linear on each cone of $\Fan_m$ and has the value $1$ at all $\rho_\nu(v)$, and $P=\{z:f(z)\le1\}$. So $\Fan_m$ is the fan of the faces of the convex polytope $P$, and it is also the normal fan of a convex polytope. The vertices of $P$ are the vectors $\rho_\nu(v)$, and they have the same length.

Status: formal proof.

Lean:

- `ClusterFan.Rank_two_polytopal`, proof in `Library/Steps/Fussi2poly.lean`
- `ClusterFan.Dihedral_polytopal`, proof in `Library/Steps/Fussi2poly.lean`
- `ClusterFan.Proposition_9_2_a`, proof in `Library/Steps/Viii1step.lean`
- `ClusterFan.Proposition_9_2_b`, proof in `Library/Steps/Ftdih.lean`

Note: all m >= 1: Rank_two_polytopal, and Dihedral_polytopal with the Coxeter matrix of I_2(h); the other theorems are for m = 1.

Hypotheses: no published theorem is assumed.

<a id="geometry-5-3"></a>
## Theorem 5.3 of the geometry paper

Printed text (label `thm:a3`):

> Let $W$ be of type $A_3$, with the nodes $1,2,3$ along the diagram and with either colouring. Let $m\ge2$ and $\theta=\frac{m\pi}{4m+2}$, and let $b$ be a real number with
> \[
> \sin\theta+\cos\theta<b<\frac2{\sin\theta+\cos\theta} .
> \]
> The function on $\VC$ that is linear on each cone of $\Fan_m$ and has the values $1$, $b$ and $1$ at all vectors $\zeta^kg\omega_1$, $\zeta^kg\omega_2$ and $\zeta^kg\omega_3$, respectively, is strictly convex. So $\Fan_m$ is the fan of the faces of the convex hull of the vectors $\zeta^kg\omega_1$, $b^{-1}\zeta^kg\omega_2$ and $\zeta^kg\omega_3$, with $k\in\Z$ and $g\in W$. These vectors are the vertices of this polytope. The fan $\Fan_m$ is also the normal fan of a convex polytope. The number $b=\sqrt2$ is in the interval for every $m$.

Status: formal proof.

Lean:

- `ClusterFan.Type_A3_polytopal`, proof in `Library/Steps/A3poly.lean`
- `ClusterFan.Uniform_A3`, proof in `Library/Uniform/Higher.lean`

Note: Uniform_A3 is a second theorem with the same statement. In both, the set for the normal fan is given by inequalities, and that it is bounded is not stated; Classification says that the fan is the normal fan of the convex hull of a finite set.

Reader's comparison of `ClusterFan.Uniform_A3`: **FAITHFUL**. The set for the normal fan is given by inequalities; that it is bounded is not stated.

Hypotheses: no published theorem is assumed.

<a id="geometry-5-4"></a>
## Lemma 5.4 of the geometry paper

Printed text (label `a3:test`):

> Let $m\ge2$. For any two tight pairs $(S,k)$ and $(T,l)$ with different vectors put
> \[
> i=|S|,\quad j=|T|,\quad z=|S\mathbin{\triangle}T|,\quad
> u=|i-j|,\quad v=\min(i+j,2h-i-j).
> \]
> Let $d$ be the distance of $k$ and $l$ modulo $2L$, with $0\le d\le L$. Suppose that for every such $\lambda$ and every such pair of vectors,
> \begin{equation}
> z>u\ \Longrightarrow\ d\ge mz+1,\qquad
> z<v\ \Longrightarrow\ d\le mz+1 .
> \end{equation}
> Then the function linear on the cones with these heights is strictly convex.

Status: formal proof.

Lean:

- `ClusterFan.Distance_test`, proof in `Library/Uniform/Distance.lean`

Note: as printed, for each rank n >= 1 and each m >= 2; Lean also says that the function exists and is unique. No theorem in the list says that some heights satisfy the condition on the distances.

Reader's comparison of `ClusterFan.Distance_test`: **FAITHFUL**. It adds that the function exists and is unique.

Hypotheses: no published theorem is assumed.

<a id="geometry-6-1"></a>
## Theorem 6.1 of the geometry paper

Printed text (label `pt:thm`):

> Let $W$ be a finite irreducible reflection group of rank $n$, with either colouring. Consider the following four statements.
> \begin{enumerate}
> \item There is a strictly convex function on $\VC$ that is linear on each cone of $\Fan(W)$.
> \item $\Fan(W)$ is the fan of the faces of a convex polytope with $0$ in its interior.
> \item $\Fan(W)$ is the normal fan of a convex polytope.
> \item The spectral radius of the matrix $N$ is less than $2$.
> \end{enumerate}
> The following holds.
> \begin{enumerate}
> \item[(a)] If $n\ge3$ and $W$ has more than $10$ reflections, then none of the four statements holds. So $\Fan(W)$ is neither the fan of the faces of a convex polytope nor the normal fan of a convex polytope.
> \item[(b)] The statements (1), (2) and (3) are equivalent, and each of them implies (4).
> \item[(c)] If $n\le2$, then the four statements hold.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_9_17_a`, proof in `Library/Steps/Fanrad.lean`
- `ClusterFan.Theorem_9_17_b`, proof in `Library/Steps/Fanthm3.lean`
- `ClusterFan.Theorem_9_17_c`, proof in `Library/Steps/Fanatypea.lean`
- `ClusterFan.Theorem_9_17_d`, proof in `Library/Steps/Fanb3h.lean`
- `ClusterFan.Theorem_9_17_e`, proof in `Library/Steps/Fantight.lean`
- `ClusterFan.Theorem_9_17_f`, proof in `Library/Steps/Fanthm2.lean`
- `ClusterFan.Proposition_9_20_b`, proof in `Library/Steps/Fanend.lean`

Note: (b) and (c) for every n are also in Proposition_9_20_b.

Hypotheses: no published theorem is assumed.

<a id="geometry-6-2"></a>
## Theorem 6.2 of the geometry paper (three types)

Printed text (label `pt:types`):

> Let $W$ be of type $A_3$, $A_4$ or $B_3$, with either colouring. Then the four statements of Theorem 6.1 hold. In particular, $\Fan(W)$ is the fan of the faces of a convex polytope.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_9_18_a`, proof in `Library/Steps/Fanatypea.lean`
- `ClusterFan.Theorem_9_18_b`, proof in `Library/Steps/Fantight.lean`
- `ClusterFan.Theorem_9_18_c`, proof in `Library/Steps/Fanb3h.lean`
- `ClusterFan.Theorem_9_18_d`, proof in `Library/Steps/Fanb3h.lean`
- `ClusterFan.Uniform_polytopes`, proof in `Library/Uniform/Polytope.lean`
- `ClusterFan.Uniform_heights`, proof in `Library/Uniform/Small.lean`

Note: Uniform_polytopes has the statements (2) and (3), and Uniform_heights has the statement (4), for each group with n >= 3 and at most 10 reflections, with proofs that use no list of types; for these groups statement (1) is in Uniform_first_level.

Reader's comparison of `ClusterFan.Uniform_polytopes`: **WEAKER**. It has only the statements (2) and (3) of the four. Statement (1) is in Uniform_first_level and (4) is in Uniform_heights. Theorem_9_18_a to Theorem_9_18_d are the theorems for the three types.

Reader's comparison of `ClusterFan.Uniform_heights`: **FAITHFUL**. For statement (4). The numbers of the printed vector are not in the statement.

Hypotheses: no published theorem is assumed.

<a id="geometry-6-3"></a>
## Proposition 6.3 of the geometry paper

Printed text (label `pt:suff`):

> Let $f_i>0$, $i\in I$, be numbers with $f_{i^*}=f_i$ and $\sum_jN_{ij}f_j<2f_i$ for all $i\in I$. Then the function $f$ on $\VC$ that is linear on each cone of $\Fan(W)$ and has the value $f_i$ at all vectors $\zeta^kg\omega_i$ is strictly convex. Such numbers $f_i$ exist if and only if the spectral radius of $N$ is less than $2$. So the four statements of Theorem 6.1 are equivalent for every $W$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_9_20_a`, proof in `Library/Steps/Fanstartall.lean`
- `ClusterFan.Proposition_9_20_b`, proof in `Library/Steps/Fanend.lean`
- `ClusterFan.Uniform_sufficiency`, proof in `Library/Uniform/Sufficiency.lean`

Note: each W: Proposition_9_20_a. Uniform_sufficiency is a second theorem, only for n >= 3.

Reader's comparison of `ClusterFan.Uniform_sufficiency`: **WEAKER**. It is for n >= 3, and the print is for each W. Proposition_9_20_a has no condition on the rank; the reader did not read that theorem.

Hypotheses: no published theorem is assumed.

<a id="geometry-6-4"></a>
## Lemma 6.4 of the geometry paper

Printed text (label `pt:shape`):

> Let $n\ge3$. The following conditions are equivalent.
> \begin{enumerate}
> \item $nh\le20$.
> \item $(n-2)(h-4)\le2$.
> \item For some integers $r\ge1$ and $d\ge0$ with $r+d\le2$, the diagram is a path on $r+2$ nodes. Its first $r$ edges are simple and the last edge has label $3+d$.
> \end{enumerate}
> In (3) we have $h=r+3+d(r+1)$ and $(n-2)(h-4)=2(r+d-1)$.

Status: formal proof.

Lean:

- `ClusterFan.Small_diagrams`, proof in `Library/Uniform/Shape.lean`

Note: Lean also says that h >= 4.

Reader's comparison of `ClusterFan.Small_diagrams`: **FAITHFUL**. It adds that h is at least 4.

Hypotheses: no published theorem is assumed.

<a id="geometry-7-1"></a>
## Question 7.1 of the geometry paper

Printed text:

> Is the simplicial complex of $\Fan(W)$ isomorphic to the boundary complex of a convex polytope for every $W$? By Theorem A, $\Fan(W)$ is the fan of the faces of a convex polytope if and only if $n\le2$ or $W$ is of type $A_3$, $A_4$ or $B_3$. So the answer is yes for these groups. We do not know the answer for $H_3$ and $F_4$, for example. Now let $W$ be any group for which there is such a polytope, and take one. Suppose that $W$, multiplication by $\zeta^2$ and complex conjugation act on its vertices as on the rays of $\Fan(W)$, by affine maps. Then, with the barycentre of the vertices as the origin, the fan of its faces is the image of $\Fan(W)$ under a linear isomorphism (Theorem 7.4). So if $n\ge3$ and $W$ is not of type $A_3$, $A_4$ or $B_3$, no such polytope has all these symmetries.

Status: question of the paper. Its last sentence is a claim, with a formal proof.

Lean, theorems for the last sentence and for the known facts that the text states:

- `ClusterFan.No_symmetric_polytope`, proof in `Library/Steps/Geolastq.lean`
- `ClusterFan.No_symmetric_polytope_data`, proof in `Library/Steps/Geolastq.lean`
- `ClusterFan.Question_8_5_a`, proof in `Library/Steps/Rem8.lean`
- `ClusterFan.Question_8_5_b`, proof in `Library/Steps/Viii1step.lean`
- `ClusterFan.Question_8_5_c`, proof in `Library/Steps/Fanatypea.lean`
- `ClusterFan.Question_8_5_d`, proof in `Library/Steps/Fanb3h.lean`
- `ClusterFan.Question_8_5_e`, proof in `Library/Steps/Fantight.lean`
- `ClusterFan.Question_8_5_f`, proof in `Library/Steps/Fanb3h.lean`

Note: a question, with one claim: the last sentence is No_symmetric_polytope, and No_symmetric_polytope_data says that the data in its hypotheses exist. The other theorems are the known facts that the text states.

Reader's comparison of `ClusterFan.No_symmetric_polytope`: **FAITHFUL**. The polytope spans the space X; a polytope in a larger space is covered through its affine span.

<a id="geometry-7-2"></a>
## Theorem 7.2 of the geometry paper

Printed text (label `thm:dlink`):

> Let $W$ be a finite irreducible reflection group, with either colouring. Let $v=[(t,i);y]$ be a vertex of $\CPF(W)$, and put $J=I\setminus\{i\}$.
> \begin{enumerate}
> \item The two copies of $v$ form a face of $\Delta(W)$.
> \item There are an element $f\in W$ and an isomorphism $\Phi$ from $\Delta(W_J)$ onto the link of this face in $\Delta(W)$ with the following properties. The elements of $W$ that fix $v$ form the group $fW_Jf^{-1}$. The map $\Phi$ sends vertices of the first copy to the first copy and vertices of the second copy to the second copy. For all $g\in W_J$ and all vertices $x$ of $\Delta(W_J)$ we have $\Phi(gx)=fgf^{-1}\,\Phi(x)$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_8_6`, proof in `Library/Steps/Fanlinkd.lean`

Note: the theorem takes the irreducible components of W_J as data (IsComps); Negative_simple_link_data says that they exist.

Hypotheses: no published theorem is assumed.

<a id="geometry-7-3"></a>
## Corollary 7.3 of the geometry paper

Printed text (label `cor:dlinkpoly`):

> Let $W$ be a finite irreducible reflection group of rank $n\ge2$, with either colouring. Suppose that $\Delta(W)$ is isomorphic to the boundary complex of a convex polytope. Let $i\in I$ and $J=I\setminus\{i\}$. Then $\Delta(W_J)$ is isomorphic to the boundary complex of a convex polytope, and so is $\Delta(W_k)$ for each irreducible component $W_k$ of $W_J$.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_8_7`, proof in `Library/Steps/Fanlinkd.lean`

Note: the theorem takes the irreducible components of W_J as data (IsComps); Negative_simple_link_data says that they exist.

Hypotheses: no published theorem is assumed.

<a id="geometry-7-4"></a>
## Theorem 7.4 of the geometry paper

Printed text (label `thm:sympoly`):

> Let $W$ be a finite irreducible reflection group of rank $n$, with either colouring. Let $X$ be a real vector space of dimension $2n$, and let $P\subset X$ be a convex polytope of dimension $2n$. Let $\phi$ be an isomorphism from the simplicial complex of $\Fan(W)$ onto the boundary complex of $P$. Let $g$ run over the maps $z\mapsto wz$, $w\in W$, $z\mapsto\zeta^2z$ and $z\mapsto\overline z$ of $\VC$. Suppose that for each $g$ there is an affine map $T_g$ of $X$ with $T_g\phi(v)=\phi(gv)$ for all vertices $v$ of the complex. Here $g$ acts on the vertices as it acts on the rays of $\Fan(W)$. Let $b$ be the barycentre of the vertices of $P$. Then there is a linear isomorphism $\Theta\colon\VC\to X$ with the following properties.
> \begin{enumerate}
> \item For each cone of $\Fan(W)$, its image under $z\mapsto b+\Theta(z)$ is the cone with the apex $b$ over the corresponding face of $P$. So $z\mapsto b+\Theta(z)$ carries $\Fan(W)$ to the fan of the faces of $P$ with the apex $b$.
> \item $T_g(b+\Theta(z))=b+\Theta(g(z))$ for each of the maps $g$ and all $z\in\VC$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Theorem_9_21`, proof in `Library/Steps/Sympoly.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-8-1"></a>
## Lemma 8.1 of the geometry paper

Printed text (label `lem:atlas`):

> Let $\mathcal E$ belong to $W$. There is a homeomorphism $\vartheta\colon\mathcal T\to\mathcal X$ with $\phi(\mathfrak v_0)\circ\vartheta=q_O$, where $O$ is identified with $I(\mathfrak v_0)$, and $(\vartheta\times\vartheta)^{-1}(\mathcal S)=\mathcal S_W$, where
> \[
> \mathcal S_W=\Bigl\{(\varphi,\psi)\in\mathcal T\times\mathcal T:\ \begin{array}{l}\text{for some cluster $C$ and all $a\in C$,}\\ q_C(\psi)_a>0,\text{ or }q_C(\psi)_a=0\text{ and }q_C(\varphi)_a>0\end{array}\Bigr\}.
> \]
> For each vertex $\mathfrak v$ there are a cluster $C$ and a bijection $C\to I(\mathfrak v)$ that carries $B^C$ to the matrix at $\mathfrak v$ and $q_C$ to $\phi(\mathfrak v)\circ\vartheta$. Each cluster occurs for some vertex.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_10_4_a`, proof in `Library/Steps/Viii10b.lean`
- `ClusterFan.Lemma_10_4_b`, proof in `Library/Steps/Fliso6.lean`
- `ClusterFan.Lemma_10_4_c`, proof in `Library/Steps/Fliso3.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-8-2"></a>
## Theorem 8.2 of the geometry paper

Printed text (label `thm:stab`):

> Let $W$ be a finite irreducible reflection group.
> \begin{enumerate}
> \item The map $\Pi\colon\VC\to\mathcal T\times\mathcal T$ is continuous, proper and surjective, and its fibres are the orbits of $W$.
> \item Let $\mathcal E$ be an exchange graph that belongs to $W$. Then $(\vartheta\times\vartheta)\circ\Pi$ induces a homeomorphism $\VC/W\to\mathcal X\times\mathcal X$ that maps $\VC^{\mathrm{reg}}/W$ onto $\mathcal S$.
> \end{enumerate}
> In particular the cluster stability space $\mathcal S$ is homeomorphic to $\VC^{\mathrm{reg}}/W$, it is open in $\mathcal X\times\mathcal X$ and path connected, and $\VC^{\mathrm{reg}}\to\mathcal S$ is a covering map, the quotient by a free action of $W$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_10_5`, proof in `Library/Steps/Join68.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-8-3"></a>
## Lemma 8.3 of the geometry paper

Printed text (label `lem:mirror`):

> Assume part \textup{(1)} of Theorem 8.2, and let $\mathcal E$ be an exchange graph that belongs to $W$. Let $z\in\VC$, $(\varphi,\psi)=\Pi(z)$ and $A=\operatorname{supp}\psi$. The following are equivalent.
> \begin{enumerate}
> \item A reflection of $W$ fixes $z$.
> \item There are a cluster $C\supset A$ and a label $x\in C\setminus A$ with $q_C(\varphi)_x=0$.
> \item The point $(\vartheta\times\vartheta)(\varphi,\psi)$ is not in $\mathcal S$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Mirror_lemma`, proof in `Library/Steps/Mirrorsplit.lean`
- `ClusterFan.Mirror_lemma_data`, proof in `Library/Steps/Mirrorsplit.lean`
- `ClusterFan.Lemma_10_6`, proof in `Library/Steps/Viii10c.lean`

Note: Mirror_lemma has the printed clauses only and assumes no cited theorem; Mirror_lemma_data says that the objects of the lemma exist. Lemma_10_6 is the form of the earlier version: it also has a clause that assumes the topological form of Theorem 9.4 of Bridgeland and Ruddat.

Reader's comparison of `ClusterFan.Mirror_lemma`: **EQUAL**.

Reader's comparison of `ClusterFan.Mirror_lemma_data`: **EQUAL**. The claim that the objects of the lemma exist, which is not in the printed lemma. The map from the cluster functions is stated as a bijection and not as a homeomorphism.

Hypotheses: see the note.

<a id="geometry-8-4"></a>
## Corollary 8.4 of the geometry paper (stabilizers)

Printed text (label `cor:stabrank`):

> Let $z\in\VC$, let $W_z$ be the stabilizer of $z$ in $W$, and let $(\varphi,\psi)=\Pi(z)$ and $A=\operatorname{supp}\psi$. For a cluster $C\supset A$ put $Z_C=\{x\in C\setminus A:q_C(\varphi)_x=0\}$. For $\delta>0$ let $\chi_\delta\in\mathcal T$ be the function with (8.5).
> \begin{enumerate}
> \item There is $J\subset I$ such that $W_z$ is conjugate to $W_J$, and $|J|$ is the largest of the numbers $|Z_C|$ for the clusters $C\supset A$.
> \item For all small $\delta>0$ we have $|J|=n-|\operatorname{supp}\chi_\delta|$.
> \item Let $|Z_C|=|J|$, and let $f^0_a$, $a\in C$, be the basis of $V$ that is dual to the vectors $l_a$ for the lifts in $[0,h+1]$. Then $W_z$ is conjugate to the group generated by the reflections in the roots $f^0_x$, $x\in Z_C$.
> \item The sets $Z_C$, the number $|J|$ and the conjugacy class of $W_z$ depend only on the supports of $\varphi$ and $\psi$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Stabilizer_rank`, proof in `Library/Steps/Qrank.lean`

Note: Lean writes the largest number as an upper bound for all clusters and a cluster with equality, and the rank of the stabilizer as the codimension of its fixed space.

Hypotheses: no published theorem is assumed.

<a id="geometry-8-5"></a>
## Proposition 8.5 of the geometry paper

Printed text (label `prop:sheets`):

> Let $C=E\cup\{x\}$ and $C'=E\cup\{x'\}$ differ by a flip, and take the lifts of $x$ and $x'$ in $[0,h+1]$. Let $u$ be the reflection in the hyperplane spanned by the $l_e$ for the lifts of $e\in E$ in $[0,h+1]$; it is in $W$. Let $\varphi\in\mathcal T$, $\psi\in\mathcal T_C\cap\mathcal T_{C'}$ and $\epsilon=1$ if $t_x<t_{x'}$, $\epsilon=-1$ if $t_x>t_{x'}$. Then
> \[
> \sigma_{C'}(\varphi,\psi)=\begin{cases}u\,\sigma_C(\varphi,\psi)&\text{if }\epsilon\,q_C(\varphi)_x>0,\\\sigma_C(\varphi,\psi)&\text{if }\epsilon\,q_C(\varphi)_x<0.\end{cases}
> \]
> If $C$ is the cluster of the negative simple roots and $x=-\alpha_i$, then $u=s_i$.

Status: formal proof.

Lean:

- `ClusterFan.Proposition_10_7`, proof in `Library/Steps/Viii1step.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-8-6"></a>
## Lemma 8.6 of the geometry paper

Printed text (label `lem:stab-charts`):

> Let $C$ be a cluster and $A\subset C$.
> \begin{enumerate}
> \item The maps $\bar q_C\colon\mathcal T\to\R^C$ and $\mathrm w_C\colon\mathcal T\times\mathcal T\to\C^C$ are homeomorphisms. The set $U(C,A)$ is open in $\mathcal T\times\mathcal T$.
> \item The set $\mathcal S_W$ is the union of the sets $U(C,A)$ for all clusters $C$ and all $A\subset C$.
> \item Let $(\varphi,\psi)\in U(C,A)$, and let $D$ be a cluster that contains $\operatorname{supp}\psi$. Then
> \begin{equation}
> q_D(\varphi)_d+\ii\,q_D(\psi)_d=\sum_{a\in C}G_{da}\,\mathrm w_C(\varphi,\psi)_a\qquad(d\in D),
> \end{equation}
> and $q_D(\psi)_d=\psi(d)$. The matrix $(G_{da})_{d\in D,\,a\in C}$ is invertible.
> \item Let $C'$ be a cluster and $A'\subset C'$. Near each point of $U(C,A)\cap U(C',A')$ we have $\mathrm w_{C'}=N\,\mathrm w_C$ with one invertible real matrix $N$. So the restrictions of the maps $\mathrm w_C$ to the sets $U(C,A)$ are the charts of a complex structure on $\mathcal S_W$.
> \item Let $\mathcal E$ be an exchange graph that belongs to $W$. The map (8.9) does not depend on $D$, and it is the restriction of $\mathrm w_C$ to $U(C,A)$. So the charts (8.9) give a complex structure on $\mathcal S$, and $\vartheta\times\vartheta\colon\mathcal S_W\to\mathcal S$ is biholomorphic. For simply laced $W$ this is the complex structure of [7, Section 8.3].
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Lemma_10_8_a`, proof in `Library/Steps/Fliso3.lean`
- `ClusterFan.Lemma_10_8_b`, proof in `Library/Steps/Clhalf.lean`
- `ClusterFan.Proposition_10_10_a`, proof in `Library/Steps/Fliso3.lean`
- `ClusterFan.Proposition_10_10_b`, proof in `Library/Steps/Brchart.lean`

Note: part (5): Proposition_10_10_a and Proposition_10_10_b.

Hypotheses: no published theorem is assumed.

<a id="geometry-8-7"></a>
## Theorem 8.7 of the geometry paper

Printed text (label `thm:stab-hol`):

> Let $W$ be a finite irreducible reflection group of rank $n$, with either colouring.
> \begin{enumerate}
> \item The cluster stability space $\mathcal S_W$ is a Hausdorff complex manifold of dimension $n$ with a countable base.
> \item There is a biholomorphic map $\Psi\colon\VC^{\mathrm{reg}}/W\to\mathcal S_W$ with the following properties. The composition $\VC^{\mathrm{reg}}\to\VC^{\mathrm{reg}}/W\to\mathcal S_W$ of the quotient map and $\Psi$ is locally biholomorphic. It is a covering map, the quotient by the free action of $W$. For each point $y$, the map $\Psi$ induces an isomorphism from $\pi_1(\VC^{\mathrm{reg}}/W,y)$ onto $\pi_1(\mathcal S_W,\Psi(y))$.
> \item For the map $\Psi$ of \textup{(2)}, let $x_0\in\VC^{\mathrm{reg}}$, and let $U(C,A)$ contain the image of $x_0$ in $\mathcal S_W$. Then the composition of $\VC^{\mathrm{reg}}\to\mathcal S_W$ and $\mathrm w_C$ has $n$ coordinates near $x_0$. Their germs at $x_0$ are a basis of the space of the germs of holomorphic functions $p$ at $x_0$ with, for all $\xi,\eta\in V$,
> \begin{equation}
> \partial_\xi\partial_\eta p\,(x)=\frac12\sum_{\beta>0}\frac{\ip\beta\xi\,\ip\beta\eta}{\ip\beta x}\,\partial_\beta p\,(x),\qquad\partial_xp\,(x)=\frac{h+2}2\,p(x),
> \end{equation}
> where $\beta$ runs over the positive roots.
> \item Let $\mathcal E$ be an exchange graph that belongs to $W$, and let $\mathcal S$ be its cluster stability space, with the complex structure of Lemma 8.6(5). Then $(\vartheta\times\vartheta)\circ\Psi$ is a biholomorphic map from $\VC^{\mathrm{reg}}/W$ onto $\mathcal S$.
> \end{enumerate}
> So the cluster stability space and $\VC^{\mathrm{reg}}/W$ are isomorphic complex manifolds, for every finite irreducible $W$.

Status: formal proof.

Lean:

- `ClusterFan.Theorem_10_9_a`, proof in `Library/Steps/Holall.lean`
- `ClusterFan.Theorem_10_9_b`, proof in `Library/Steps/Fliso3.lean`
- `ClusterFan.Theorem_10_9_c`, proof in `Library/Steps/Clmfd.lean`
- `ClusterFan.Theorem_10_9_d`, proof in `Library/Steps/Clsol.lean`
- `ClusterFan.Theorem_10_9_e`, proof in `Library/Steps/Brchart.lean`
- `ClusterFan.Complex_structure_printed`, proof in `Library/Steps/Periodcite.lean` and `Library/Steps/Stabholprint.lean`

Note: Theorem_10_9_b is the whole theorem, with another proof than the printed one and without a cited hypothesis. Complex_structure_printed has the same conclusion and the steps of the printed proof, with two differences; its hypothesis is the used part of Proposition A.13 of W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups* (January 2027), at the level 1. Lemma A.10 of that paper is not assumed.

Reader's comparison of `ClusterFan.Complex_structure_printed`: **EQUAL**. The conclusion, and apart from it the hypothesis. The reader found the hypothesis STRONGER than the quoted proposition only because its definition is for every level `m`; the theorem uses the level 1. The hypothesis has no own clause that the map is biholomorphic. The homeomorphism for the exchange graph is any one with the printed coordinates; Lean does not state here that it exists.

Hypotheses: no theorem of another paper is assumed, except in `Complex_structure_printed`. There the hypothesis is `PERIODCITE.FullPeriod cs χ 1`, the used clauses of Proposition A.13 of W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups* (January 2027), in the words of the repository of that paper (<https://github.com/latitude441/milnor-fibres-lean>). That repository has a formal proof of the proposition (`RealForms.full_period_map_real`).

<a id="geometry-8-8"></a>
## Corollary 8.8 of the geometry paper

Printed text (label `cor:stab`):

> For every quiver $Q$ whose underlying graph is a connected simply laced Dynkin diagram, the complex manifolds $\operatorname{Stab}(\mathcal D)/\operatorname{Br}(\mathcal D)$ and $\VC^{\mathrm{reg}}/W$ are isomorphic.

Status: formal proof.

Lean:

- `ClusterFan.Corollary_10_11_a`, proof in `Library/Steps/Brchart.lean`
- `ClusterFan.Corollary_10_11_b`, proof in `Library/Steps/Brchart.lean`
- `ClusterFan.Corollary_10_11_c`, proof in `Library/Steps/Brchart.lean`
- `ClusterFan.Stab_quotient`, in `ClusterFan/CentralCharge.lean`, proof in `Library/Stab/Stabend.lean`
- `GINZHAT.stab_quotient_completion`, proof in `ClusterFan/Completion.lean`
- `ClusterFan.Cluster_comparison`, in `ClusterFan/CentralCharge.lean`, proof in `Library/Stab/Stabend.lean`
- `GINZHAT.cluster_comparison_completion`, proof in `ClusterFan/Completion.lean`
- `GINZHAT.comparison_exists`, proof in `ClusterFan/Completion.lean`: the data of `cluster_comparison_completion` exist, and the two spaces, `Stab(D)/Br(D)` and the cluster stability space, are isomorphic complex manifolds

Note: the paper defines `D` with the complete Ginzburg algebra of `Q`, and `GINZHAT.stab_quotient_completion` is the corollary for this algebra. `A` with the map `ι` and the filtration `F` is any completion of the Ginzburg algebra for the powers of the arrow ideal, in the graded sense (`GINZHAT.IsCompletion`, in `Library/Stab/Complete.lean`). `GINZHAT.self_completion` says that a completion exists. The theorem says that simple objects `S_i` of the nodes exist; that for each choice of them `Stab(D)/Br(D)` has a complex structure whose charts are the central charges `(Z(S_i))_i` on local lifts; and that with each such structure it is a complex manifold that is biholomorphic to `V_ℂ^reg/W`. `ClusterFan.Stab_quotient` says the same for the Ginzburg algebra that is not completed. The two `cluster_comparison` theorems are Theorem 9.4 of Bridgeland and Ruddat for these quivers, and `GINZHAT.comparison_exists` is this theorem together with the existence of its data. These three do not mention `V_ℂ^reg/W` and are not the corollary; they are in this list because the printed proof of the corollary cites Theorem 9.4. The older theorem `Corollary_10_11_a` takes that theorem as a hypothesis (`BRCHART.BridgelandRuddat94For`); `Corollary_10_11_b` and `Corollary_10_11_c` have no such hypothesis and give the part on the cluster stability space.

Differences in form from the print: the dg modules are right modules, and the statement is for all orientations of the diagram; `Br(D)` is the group of the permutations of `Stab(D)` that the spherical twists generate; the stability conditions have the support property, where the source of the category says "locally finite". For this category the two agree by Section 9.3 of Bridgeland and Ruddat. This agreement is not proved in Lean.

Hypotheses: no published theorem is assumed in the four theorems that are new in `cluster-fan-v1.9`, and none in `GINZHAT.comparison_exists`, which is new in `cluster-fan-v1.10`.

<a id="geometry-8-9"></a>
## Remark 8.9 of the geometry paper

Printed text (label `rem:stab-BR`):

> The corollary uses only the statement of [7, Theorem 9.4]. The printed proof of that theorem does not write out one step, and we add it here. The step is that the stability conditions near a given one belong to points of the same chart. We identify $\mathcal S_W$ with $\mathcal S$ by $\vartheta\times\vartheta$. Let $p=(\varphi,\psi)$ be a point of $\mathcal S$, let $C$ be a cluster as in the definition of $\mathcal S_W$, and let $A=\operatorname{supp}\psi$. So $A\subset C$ and $p\in U(C,A)$. The numbers $Z=\mathrm w_C(p)$ are the central charges of the simple objects for a stability condition that belongs to $p$. A stability condition near this one belongs to a point $p'=(\varphi',\psi')$ of $\mathcal S$. Let $Z'$ be its central charges at the same simple objects as for $Z$. Then
> \[
> Z'=(G^{DC})^{-1}\bigl(q_D(\varphi')+\ii\,\psi'|_D\bigr)
> \]
> for a cluster $D$ that contains $\operatorname{supp}\psi'$. This formula is shown in the proof of [7, Theorem 9.4], and it does not assume that $p'\in U(C,A)$. There the heart that belongs to $C$ is a right tilt of the heart of the nearby stability condition, which belongs to $D$. So by [7, Theorem 9.1 and Section 9.2] the change between the two bases of classes of simple objects is the linear map that appears in the chart (8.9). The proof concludes that $Z'=\mathrm w_C(p')$. For this we need $p'\in U(C,A)$, because outside this set $q_D(\varphi')$ can be different from $G^{DC}q_C(\varphi')$.
> The map $\mathrm w_C$ is open on $U(C,A)$. So, for $Z'$ near $Z$, we have $Z'=\mathrm w_C(p'')$ for a point $p''=(\varphi'',\psi'')$ of $U(C,A)$. By Corollary 2.17 and (8.6) the imaginary part of $Z'$ is $\bar q_C(\psi')$, and it is also $\bar q_C(\psi'')$. The map $\bar q_C$ is injective, so $\psi'=\psi''$, and $D$ contains $\operatorname{supp}\psi''$. Then the real part of (8.10) for $p''$ is $q_D(\varphi'')=G^{DC}\operatorname{Re}Z'=q_D(\varphi')$. So $p'=p''$.

Status: formal proof.

Lean:

- `ClusterFan.Remark_10_12_a`, proof in `Library/Steps/Fliso6.lean`
- `ClusterFan.Remark_10_12_b`, proof in `Library/Steps/Brchart.lean`
- `ClusterFan.Remark_10_12_c`, proof in `Library/Steps/Brchart.lean`
- `ClusterFan.Remark_10_12_d`, proof in `Library/Steps/Fliso3.lean`
- `ClusterFan.Remark_10_12_e`, proof in `Library/Steps/Brchart.lean`

Note: the step that the remark adds has no hypothesis; Remark_10_12_b and Remark_10_12_c state Corollary 8.8 with the named hypothesis of `Corollary_10_11_a`; the sentences on the printed proof of the cited theorem have no Lean theorem.

Hypotheses: see the note.

<a id="geometry-b-1"></a>
## Lemma B.1 of the geometry paper

Printed text (label `iso:twist`):

> Let $C$ and $D$ be clusters, $a\in C$ and $b\in D$. Then $K_{ab}=-G_{a^+b}$, where the left side is for the pair $(C,D)$ as in $K^{CD}$ and the right side for the pair $(C^+,D)$. So the inverse of $G^{DC}$ is the matrix $\bigl(-G_{a^+b}\bigr)_{a\in C,b\in D}$, and each of its rows has entries of one sign, not all $0$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_VI_29`, proof in `Library/Steps/Fliso8.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-b-2"></a>
## Lemma B.2 of the geometry paper

Printed text (label `iso:W`):

> Let $C$ and $D$ be clusters that contain $A$, and let $\varphi\in\mathcal T$ with $q_C(\varphi)_a\ge0$ for all $a\in C\setminus A$. Then $q_D(\varphi)=G^{DC}q_C(\varphi)$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_VI_36`, proof in `Library/Steps/Fliso6.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-b-3"></a>
## Lemma B.3 of the geometry paper

Printed text (label `iso:lem-barq`):

> The map $\bar q_C$ is a homeomorphism of $\mathcal T$ onto $\R^C$, linear on each cone $\mathcal T_D$, with $\bar q_C(\psi)=(G^{DC})^{-1}\psi|_D$ for $\psi\in\mathcal T_D$. In particular $\bar q_C(\psi)=\psi|_C$ for $\psi\in\mathcal T_C$.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_VI_37`, proof in `Library/Steps/Fliso3.lean`

Hypotheses: no published theorem is assumed.

<a id="geometry-b-4"></a>
## Lemma B.4 of the geometry paper

Printed text (label `iso:compare`):

> Let $z_0\in\VC^{\mathrm{reg}}$, $(\varphi_0,\psi_0)=\Pi(z_0)$ and $A_0=\operatorname{supp}\psi_0$.
> \begin{enumerate}
> \item There are a cluster $C_*\supset A_0$ with $\Pi(z_0)\in U(C_*,A_0)$ and a facet $P_*$ at $z_0$ over $C_*$.
> \item Let $Q$ be the flat chart at $z_0$ that belongs to $P_*$. Then $Q=\ii\,\overline{\mathrm w_{C_*}\circ\Pi}$ near $z_0$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Flat_chart_compare`, proof in `Library/Steps/Flatcharts.lean`

Note: Flat_chart_compare. The map Pi, the flat charts and the sets U(C, A) are defined as in Appendix B; the existence and the uniqueness of the flat chart are proved in the same file, so Lemma A.10 of the paper on Milnor fibres is not assumed.

Reader's comparison of `ClusterFan.Flat_chart_compare`: **EQUAL**.

Hypotheses: no published theorem is assumed.

<a id="geometry-b-5"></a>
## Lemma B.5 of the geometry paper

Printed text (label `iso:Pi-cover`):

> The restriction $\Pi\colon\mathcal M^\circ\to\mathcal S_W$ is a covering map whose fibres are the orbits of $W$, and it is antiholomorphic.

Status: formal proof.

Lean:

- `ClusterFan.Flat_chart_cover`, proof in `Library/Steps/Flatcharts.lean`
- `ClusterFan.Flat_chart_atlas`, proof in `Library/Steps/Flatcharts.lean`

Note: Flat_chart_cover: the image, the covering map, the fibres and the antiholomorphic coordinates. Flat_chart_atlas: the flat charts are the charts of the complex structure of the space, and two of them differ by a real invertible matrix near each point.

Reader's comparison of `ClusterFan.Flat_chart_cover`: **EQUAL**. Lean writes "antiholomorphic" in charts: the map is the conjugate of an invertible complex linear map of the flat chart.

Reader's comparison of `ClusterFan.Flat_chart_atlas`: **EQUAL**. The sentences of Appendix B on the flat charts. Lean compares the flat chart at a point with each flat chart at a point near it; the case of two arbitrary flat charts follows by a composition.

Hypotheses: no published theorem is assumed.

<a id="geometry-b-6"></a>
## Lemma B.6 of the geometry paper

Printed text (label `iso:flat-conj`):

> \begin{enumerate}
> \item The flat functions near a point of $\VC^{\mathrm{reg}}$ are the holomorphic solutions of (8.11).
> \item Let $x_0\in\VC^{\mathrm{reg}}$, and let $f$ be a solution of (8.11) near $\bar x_0$. Then $x\mapsto\overline{f(\bar x)}$ is a solution near $x_0$.
> \end{enumerate}

Status: formal proof.

Lean:

- `ClusterFan.Flat_functions_solutions`, proof in `Library/Steps/Flatconj.lean`
- `ClusterFan.Flat_functions_conjugate`, proof in `Library/Steps/Flatconj.lean`

Note: Flat_functions_solutions is part (1), Flat_functions_conjugate is part (2).

Reader's comparison of `ClusterFan.Flat_functions_solutions`: **EQUAL**. Part (1).

Reader's comparison of `ClusterFan.Flat_functions_conjugate`: **STRONGER**. Part (2). Lean does not assume that the group is irreducible.

Hypotheses: no published theorem is assumed.

<a id="geometry-b-7"></a>
## Lemma B.7 of the geometry paper

Printed text (label `iso:rankone`):

> Let $n=1$, $W=\{1,s_b\}$. Then $\mathrm w_O$ maps $\mathcal S_W$ onto $\C\setminus\{0\}$, and $[x]\mapsto\mathrm w_O^{-1}(b(x)^2)$ is a biholomorphic map $\mathcal U\to\mathcal S_W$ with the property of Theorem 8.7\textup{(3)}.

Status: formal proof.

Lean:

- `ClusterFan.Lemma_VI_44_a`, proof in `Library/Steps/Fliso8.lean`
- `ClusterFan.Lemma_VI_44_b`, proof in `Library/Steps/Hola1.lean`
- `ClusterFan.Lemma_VI_44_c`, proof in `Library/Steps/Clmfd.lean`

Hypotheses: no published theorem is assumed.

# Lean theorems for statements that the two papers do not print

The earlier version of the text had more numbered statements. Their Lean theorems are still in this repository, and `check.sh` checks them. The number is that of the earlier version. The row `N29` is not from the earlier version: it is a further fact on rank two that the two papers do not print.

| Earlier number | Lean theorems |
|---|---|
| lemma 4.4 | `ClusterFan.Lemma_4_4_a`, `ClusterFan.Lemma_4_4_b`, `ClusterFan.Lemma_4_4_c` |
| lemma 4.11 | `ClusterFan.Lemma_4_11` |
| lemma 4.12 | `ClusterFan.Lemma_4_12` |
| lemma 4.13 | `ClusterFan.Lemma_4_13` |
| proposition 4.14 | `ClusterFan.Proposition_4_14_a`, `ClusterFan.Proposition_4_14_b`, `ClusterFan.Proposition_4_14_c` |
| proposition 8.4 | `ClusterFan.Proposition_8_4` |
| lemma 9.1 | `ClusterFan.Lemma_9_1` |
| proposition 9.3 | `ClusterFan.Proposition_9_3_a`, `ClusterFan.Proposition_9_3_b` |
| corollary 9.5 | `ClusterFan.Corollary_9_5_a`, `ClusterFan.Corollary_9_5_b` |
| proposition 9.19 | `ClusterFan.Proposition_9_19` |
| lemma 11.14 | `ClusterFan.Lemma_11_14` |
| proposition 11.15 | `ClusterFan.Proposition_11_15` |
| corollary 11.27 | `ClusterFan.Corollary_11_27_a`, `ClusterFan.Corollary_11_27_b`, `ClusterFan.Corollary_11_27_c`, `ClusterFan.Corollary_11_27_d` |
| lemma VI.2 | `ClusterFan.Lemma_VI_2_a`, `ClusterFan.Lemma_VI_2_b`, `ClusterFan.Lemma_VI_2_c` |
| lemma VI.3 | `ClusterFan.Lemma_VI_3` |
| lemma VI.5 | `ClusterFan.Lemma_VI_5` |
| lemma VI.6 | `ClusterFan.Lemma_VI_6` |
| lemma VI.7 | `ClusterFan.Lemma_VI_7` |
| proposition VI.8 | `ClusterFan.Proposition_VI_8_a`, `ClusterFan.Proposition_VI_8_b`, `ClusterFan.Proposition_VI_8_c` |
| proposition VI.9 | `ClusterFan.Proposition_VI_9` |
| proposition VI.10 | `ClusterFan.Proposition_VI_10` |
| lemma VI.12 | `ClusterFan.Lemma_VI_12` |
| proposition VI.13 | `ClusterFan.Proposition_VI_13_a`, `ClusterFan.Proposition_VI_13_b`, `ClusterFan.Proposition_VI_13_c` |
| proposition VI.14 | `ClusterFan.Proposition_VI_14` |
| proposition VI.15 | `ClusterFan.Proposition_VI_15` |
| lemma VI.16 | `ClusterFan.Lemma_VI_16` |
| lemma VI.17 | `ClusterFan.Lemma_VI_17` |
| proposition VI.18 | `ClusterFan.Proposition_VI_18` |
| proposition VI.19 | `ClusterFan.Proposition_VI_19` |
| lemma VI.20 | `ClusterFan.Lemma_VI_20` |
| lemma VI.21 | `ClusterFan.Lemma_VI_21` |
| proposition VI.22 | `ClusterFan.Proposition_VI_22_a`, `ClusterFan.Proposition_VI_22_b` |
| proposition VI.23 | `ClusterFan.Proposition_VI_23_a`, `ClusterFan.Proposition_VI_23_b`, `ClusterFan.Proposition_VI_23_c` |
| lemma VI.24 | `ClusterFan.Lemma_VI_24` |
| lemma VI.25 | `ClusterFan.Lemma_VI_25_a`, `ClusterFan.Lemma_VI_25_b` |
| lemma VI.26 | `ClusterFan.Lemma_VI_26` |
| lemma VI.27 | `ClusterFan.Lemma_VI_27` |
| theorem VI.28 | `ClusterFan.Theorem_VI_28_a`, `ClusterFan.Theorem_VI_28_b`, `ClusterFan.Theorem_VI_28_c` |
| lemma VI.30 | `ClusterFan.Lemma_VI_30` |
| lemma VI.31 | `ClusterFan.Lemma_VI_31` |
| proposition VI.32 | `ClusterFan.Proposition_VI_32` |
| proposition VI.33 | `ClusterFan.Proposition_VI_33` |
| theorem VI.34 | `ClusterFan.Theorem_VI_34` |
| theorem VI.35 | `ClusterFan.Theorem_VI_35` |
| lemma VI.38 | `ClusterFan.Lemma_VI_38` |
| proposition VI.39 | `ClusterFan.Proposition_VI_39_a`, `ClusterFan.Proposition_VI_39_b` |
| lemma VI.40 | `ClusterFan.Lemma_VI_40` |
| lemma VI.41 | `ClusterFan.Lemma_VI_41` |
| theorem VI.42 | `ClusterFan.Theorem_VI_42` |
| theorem VI.43 | `ClusterFan.Theorem_VI_43_a`, `ClusterFan.Theorem_VI_43_b` |
| theorem N29 | `ClusterFan.Rank_two_torus` |
| theorem N58 | `ClusterFan.Solution.Colouring_exists` |
