# What the formal statements mean

This page says in words what the main Lean theorems claim, and where a reader can go wrong. `VERIFY.md` has the exact statements, and `CORRESPONDENCE.md` has all numbered statements of the two papers.

The fan paper is *Cluster parking functions and the doubled cluster fan*. The geometry paper is *Convex polytopes and cluster stability spaces from doubled cluster fans*.

## The common notions

The Lean files use these conventions. Each entry below uses them without a new explanation.

- **The group.** `cs : CoxeterSystem M W` with `Finite W` and `IsIrreducible M` is a finite irreducible Coxeter group with its simple reflections. Such a group is the same as a finite irreducible reflection group with a choice of a chamber. `B` is the set of the nodes of the diagram, and the rank `n` is `Fintype.card B`. `F18.CoxFactor` packs all of this, with a colouring, into one object `Q`.
- **The space.** `W` acts on `V`, written `B →₀ ℝ`, by the geometric representation; the simple roots are the basis. A vector of `V_ℂ` is a pair (real part, imaginary part).
- **The colouring.** `χ : Bicolouring cs` divides the nodes into two sets of commuting reflections. It is any such colouring, so the theorems hold for both colourings. `χ.order` is the Coxeter number `h`.
- **Weights.** `IsFundamentalWeights M ω` normalizes `ω` by the form with `⟨α_i, α_i⟩ = 1`. So `(1/2) ω_i` in Lean is the printed `ω_i`.
- **Complexes.** A finite simplicial complex is a finite set `Δ` of finite sets. The empty set is a face. `dim Δ` is one less than the largest number of vertices of a face, so `dim {∅} = -1`. `homology Δ i` is the reduced integral homology, `IsPure Δ` says that all maximal faces have the same dimension, and `IsCM Δ` is the printed definition of Cohen-Macaulay over ℤ (all links, the empty face included).
- **The complex `CPF(W)`** is `cpf cs χ`. A vertex is a pair of an almost positive root and a point of `V`.
- **Orbit complexes.** `orbitC Δ T` (one map) and `orbitS Δ 𝒯` (a set of maps): the vertices are the orbits that are faces, and a set of orbits is a face if its union is a face.
- **Decorations.** `k` with `IsDecoration cs χ k` gives the angle `π k_a/(h+2)` of the ray of each root `a`. It exists; `Theorem_B_a` says this.

## The main theorems, each as one statement

`ClusterFan/Challenge.lean` has one proposition for each main theorem, written from the printed text: `Theorem_Main`, `Theorem_A`, `Theorem_B`, `Theorem_C` and `Theorem_D` for the fan paper, and `Theorem_GeoA`, `Theorem_GeoB` and `Theorem_GeoC` for the geometry paper. `ClusterFan/Solution.lean` proves them. These are not the files `Challenge.lean` and `Solution.lean` in the root folder. A reader who wants to compare the main theorems with the papers can read this one file and the definitions that it uses. Its first comment lists the nine points at which the form differs from the print, and `READERS.md` has a table for each theorem, clause by clause. The theorems in the next section are the parts from which these eight are put together, and further forms.

- `Theorem_GeoA` speaks of all cones of the fan. `Classification` speaks of the maximal cones only.
- `Theorem_C` and `Theorem_Main` have the homotopy Cohen-Macaulay property and the links in the same statement. In the parts below these clauses are in `Reflections_homotopy` and `Dihedral_homotopy`.
- `Colouring_exists` says that a colouring exists for each finite irreducible group. So the theorems, which are for each colouring, hold for each group.

## The parts of the main theorems

### Fan paper: Main Theorem, part (1), homology

Lean: `ClusterFan.Main_Theorem_a`.

For each group `Q`, each integer `j` and each `w`: `KZ Q (j, w)` is the complex `K(R^j, w)`, and `Eig Q.chi (j, w)` is the space of the `z` in `V_ℂ` with `w z = e^(-2πij/(h+2)) z`. Its complex dimension is the number `s`. The clauses say, in order: the union of orbits is an isomorphism from the faces of `K` onto the faces `τ` with `R^j(w τ) = τ`; `K` is a simplicial complex; it is pure; it is Cohen-Macaulay over ℤ; its dimension is `s - 1`; its homology in degree `s - 1` is free of rank `(h + 1)^s`. The wedge of spheres is in `Main_Theorem_d`.

### Fan paper: Main Theorem, part (2), reflections

Lean: `ClusterFan.Main_Theorem_b`.

`R` and `S` are the two printed maps, as permutations of the vertices. `F` is an element of the group that they generate and not a power of `R`, so it is a reflection. `d` is the dimension of the kernel of `w² - 1`. The clauses give: a triangulated sphere (its realization is homeomorphic to the unit sphere) with two disjoint sets of vertices `P₁`, `P₂` that are all vertices, and induced complexes isomorphic to `K(F, w)` and `K(R⁻¹F, w)`; the duality of homology and cohomology in the degrees `i` and `d - 2 - i`; purity and the Cohen-Macaulay property of both complexes; the sum of the dimensions; and the description of the faces of `K(F, w)` as the faces `τ` with `F(w τ) = τ`.

### Fan paper: Main Theorem, first paragraph

Lean: `ClusterFan.Main_Theorem_c`.

`F` is any product of the maps `R` and `S`. As both maps have finite order, these are all elements of the dihedral group. The complex `orbitC (cpf …) (F ∘ w)` is pure and Cohen-Macaulay over ℤ, and the union of orbits is an isomorphism from its faces onto the faces `τ` with `F(w τ) = τ`.

### Fan paper: Main Theorem, first paragraph, the homotopy property

Lean: `ClusterFan.Dihedral_homotopy`.

`F` is any product of the maps `R` and `S`, so any element of the dihedral group. `HCMW K n` says of a complex `K`: it is pure of dimension `n - 1`, Cohen-Macaulay over ℤ and homotopy Cohen-Macaulay, and the link of each face `A`, the empty face included, has the dimension `n - |A| - 1` and is homotopy equivalent to a wedge of spheres of this dimension; their number is the absolute value of the reduced Euler characteristic of the link. A wedge of no spheres is a point. The other clauses describe the faces as in `Main_Theorem_c`.

### Fan paper: Main Theorem, part (1), and Theorem D (1), (2): the homotopy type

Lean: `ClusterFan.Main_Theorem_d`, `ClusterFan.Theorem_D_b`.

The two Lean theorems have the same statement. `H` is a set of pairs `(j, w)` with `j ≥ 0`, and `D` is a set of elements of `W`. The complex is the orbit complex of the maps `R^j ∘ w` on the part of `CPF(W)` over the common fixed space of `D`. For `D = ∅` this is the whole complex. `EF Q D H` is the common eigenspace, and `s` is its complex dimension. `WEDGES K s h` has three clauses: the realization of `K` is homotopy equivalent to a wedge of `(h + 1)^s` spheres of dimension `s - 1`; the link of each face `σ` has the dimension `s - |σ| - 1` and is homotopy equivalent to a wedge of spheres of this dimension; and `K` is homotopy Cohen-Macaulay. As `R^(h+2) = 1`, the condition `j ≥ 0` loses nothing.

### Fan paper: Theorem A, the sign law

Lean: `ClusterFan.Theorem_A`.

A cluster is given by a list `a` of its roots, with the nodes of the diagram as index set (`Lists χ a`). `IsWindow χ a a' G` says that `G` is the matrix `(G_ab)` of the pair, and `E χ a a'` is the matrix of the numbers `E_ab`. `sinM χ a a' G θ` is the matrix `sin(θ E_ab) G_ab`. The clauses give: each cluster has such a list; `G` exists and is unique; `det G ≠ 0`; `1 ≤ E_ab ≤ h + 1` if `G_ab ≠ 0`; for `0 < θ < π/(h+1)` the determinant is not zero and has the sign of `det G`; this sign is the product of the orientations of the two clusters; and there is a pair for which the determinant is `(-sin((h+1)θ))^n`, so it is zero at `π/(h+1)`. The sentence on the orientations is Theorem 3.16 of the paper; Theorem A does not print it.

### Fan paper: Theorem B, parts (1) and (2)

Lean: `ClusterFan.Theorem_B_a`.

`Xi cs χ ω k` is the fan, given by the sets of rays of its cones, and `xiRay χ k` gives the vector of each ray. `IsCompleteFan ⊤ …` says that the rays of a cone are linearly independent, two cones meet in the cone over their common rays, and each vector is in a cone. The other clauses say: each maximal cone has `2n` rays; there are `|W| Cat(W)²` maximal cones, counted as sets of rays and as sets of vectors; the vectors `ρ_1(v)`, `ρ_2(v)` span pairwise different rays, and each is a cone; and `ρ_ν(v)`, `v ∈ A`, span a cone if and only if `A` is a face of `CPF(W)`.

### Fan paper: Theorem B, the vertices and facets by places

Lean: `ClusterFan.Theorem_B_b`.

This theorem joins two descriptions of `CPF(W)`: by almost positive roots, as in the definition `cpf`, and by places, as in the text. It says which pairs are vertices, when two places give the same vertex, that the facets are the sets `{[x; g l_x]}` for a cluster and an element `g`, and that the cluster and `g` are determined by the facet.

### Fan paper: Theorem B, the linked pairs

Lean: `ClusterFan.Theorem_B_c`.

The Lean definition of the fan has a rule for pairs of vertices, `mixedAdj`. The printed definition uses linked pairs (Definition 1.1). This theorem shows that the two rules agree: if the difference of the times is from `-1` to `h + 1`, then `mixedAdj` holds if and only if one `g ∈ W` carries the two vectors `l_x`, `l_x'` to the two points. The factors `(-1)^m` belong to the lifts of a label.

### Fan paper: Theorem B, part (3), the symmetries

Lean: `ClusterFan.Theorem_B_d`.

`cones cs χ ω k` is the set of the cones as sets of vectors. It is carried to itself by each `w ∈ W` (`wmul`), by the multiplication by `ζ` (`zmul`) and by the complex conjugation (`conj`). The second part gives the images of the rays: `ζ ρ_1(v) = ρ_2(v)`, `ζ ρ_2(v) = ρ_1(R v)`, and the conjugation acts on the first copy as `S` and on the second copy as the other reflection.

### Fan paper: Theorem C, reflections

Lean: `ClusterFan.Theorem_C`.

`Kfw cs χ Refl.S w` and `Kfw cs χ Refl.SR w` are the orbit complexes of `S_1 ∘ w` and of `S_2 ∘ w`. The clauses give the subspace `E` of dimension `d = dim ker(w² - 1)`, the complete simplicial fan `Φ` in it with the two sets of rays `P₁`, `P₂`, the two isomorphisms, the duality, the purity and the Cohen-Macaulay property of both complexes, and the sum `d - 2` of the dimensions.

### Fan paper: Theorem C, the homotopy property

Lean: `ClusterFan.Reflections_homotopy`.

`Tmap Q.chi Refl.S w` is `S_1 ∘ w` and `Tmap Q.chi Refl.SR w` is `S_2 ∘ w`. There are numbers `n₁` and `n₂` with the sum `dim ker(w² - 1)` such that the two orbit complexes have the property `HCMW` for them: pure of dimension `n_ν - 1`, Cohen-Macaulay over ℤ, homotopy Cohen-Macaulay, and all links are homotopy equivalent to wedges of spheres of the dimension of the link.

### Fan paper: Theorem D, parts (1) to (4), homology

Lean: `ClusterFan.Theorem_D_a`.

`orbitS (cpf …) (Th Q.chi H)` is the complex `K`, `EH Q.chi H` is the space `E`, and `s` is its complex dimension. `HOM K s h`: `K` is pure and Cohen-Macaulay over ℤ of dimension `s - 1`, its reduced Euler characteristic is `-(-h-1)^s`, the homology in degree `s - 1` is free of rank `(h+1)^s`, and all other homology is zero. `NrmZ Q H (k, u)` is the printed condition on `g = R^k ∘ u` in part (3), and `TRACE` is the trace `(-1)^s (-h-1)^d` over ℤ and over ℚ. The last clause is part (4): one pair `p` has the same complex, the same space and the same invariant faces. The homotopy statements of (1) and (2) are in `Theorem_D_b`.

### Geometry paper: Theorem A, all groups and all levels

Lean: `ClusterFan.Classification`.

`FANONE.IsFan cs χ m Φ` says that `Φ` is a complete simplicial fan on the ray vectors of the two copies of `CPF^(m)(W)`, and that a set of vertices of one copy spans a cone if and only if it is a face of `CPF^(m)(W)`. The theorem says that a two-colouring exists, and that for each one and each `m ≥ 1` there is exactly one such `Φ`. For `m = 1` it is the doubled cluster fan `Xi`, and for `m ≥ 2` it is the fan of the linked pairs (`IsClusterFan`). `Listed M m` is the list of part (1): `n ≤ 2`, or type `A_3`, or `m = 1` and type `A_4` or `B_3`, where a type means a numbering of the nodes that carries the Coxeter matrix to that of Mathlib. `Polytopal` has three clauses: there is a convex function that is linear on each cone and strictly convex on the fan; the fan is the fan of the faces of a convex polytope with `0` in its interior; and it is the normal fan of the convex hull of a finite set of linear functions. `NotPolytopal` says that each convex function that is linear on each cone is linear, that no such function is strictly convex on the fan, and that no set has the fan as the fan of its faces or as its normal fan.

### Geometry paper: Theorem A for m = 1, with the matrix

Lean: `ClusterFan.Proposition_9_20_b`.

`N` is the matrix of the paper for `m = 1` (`IsN χ ω N`). `SmallType M` is the list for `m = 1`: `n ≤ 2`, or a numbering of the nodes carries the Coxeter matrix to that of `A_3`, `A_4` or `B_3` in Mathlib. The theorem says that each of the following is equivalent to `SmallType M`: the fan is the fan of the faces of a convex polytope with `0` in its interior; there is a strictly convex function that is linear on each cone; the fan is the normal fan of the convex hull of a finite set of linear functions; and the spectral radius of `N` is less than 2. The spectral test is not a part of the printed Theorem A; it is Theorem 6.1 of the paper.

### Geometry paper: Theorem A (2) for m ≥ 2, the cones as sets

Lean: `ClusterFan.Theorem_11_35_a`.

`n ≥ 3`, `h > 4`, `m ≥ 2`. `Fanm χ st m` is the fan `Ξ_m` as a set of cones; `st` is the map `i ↦ i*` of the nodes, which exists and is unique. `IsFanS` says that this set of cones is a complete simplicial fan with the printed rays. The next clause is the first sentence of part (2): a convex function that is linear on each cone is linear. The last three clauses say that no strictly convex function is linear on the cones, that no set `P` has the fan as the fan of its faces, and that no set of linear functions has it as its normal fan. The sets `P` are arbitrary, so this is stronger than the statement for polytopes.

### Geometry paper: Theorem A (2) for m ≥ 2, with the matrix

Lean: `ClusterFan.Theorem_11_35_b`.

The same conclusion (`NotPolytopal`) for the fan as a family of sets of rays, and the reason: the matrix `N(μ, φ)` of the text exists and is unique, and for `n ≥ 3` and `h > 4` its spectral radius is greater than 2. For `m ≥ 2` the angles are `μ = mπ/(mh+2)` and `φ = π/(mh+2)`.

### Geometry paper: Theorem A, the forms of the fan agree

Lean: `ClusterFan.Theorem_11_35_c`.

The Lean files have more than one form of the fan. This theorem shows that they are the same: a complete simplicial fan with the printed rays and the property (2) of the fan (`P12`) has the set of cones `Fanm` for `m ≥ 2`, and the set of cones of the doubled cluster fan for `m = 1`. It also gives the numbers of the maximal cones in rank 1 and 2.

### Geometry paper: Theorem B

Lean: `ClusterFan.Theorem_10_5`.

`IsPi` says that `P` is the map of the text: it forgets the element of `W` and keeps the coordinates in the cone. The map exists and is unique. It is continuous, proper and surjective, and two points have the same image if and only if they are in one orbit of `W`. `A : TropAtlas` is an exchange graph with its tropical coordinates, the condition on `A.v s₀` says that it belongs to `W`, and `A.S` is its cluster stability space. The later clauses give the homeomorphism from `V_ℂ/W` onto `X × X` that carries `V_ℂ^reg/W` onto `A.S`, and they say that `A.S` is open and path connected, that `W` acts freely on `V_ℂ^reg`, and that `V_ℂ^reg → A.S` is a covering map with the group `W`.

### Geometry paper: Theorem C

Lean: `ClusterFan.Theorem_10_9_a`.

`Orb cs` is the complex manifold `V_ℂ^reg/W`, and `CS χ` is the cluster stability space in the model of clusters. `Diffeomorph … ⊤` over ℂ is a biholomorphic map. The theorem gives a biholomorphic map `Ψ` from `V_ℂ^reg/W` onto `CS χ`. Its chart coordinates are solutions of the printed system of differential equations (`SolCoord`), the map from `V_ℂ^reg` is locally biholomorphic and a covering with the group `W`, and `Ψ` induces isomorphisms of the fundamental groups. The last clause identifies `CS χ` with the space `A.S` of each exchange graph that belongs to `W`. `HolForm` and `TubeStar` are intermediate statements of the proof.

### Geometry paper: Theorem C, the parts of Theorem 8.7

Lean: `ClusterFan.Theorem_10_9_b`.

A conjunction of twelve named statements. `S_hol` is Theorem 8.7 of the paper: the complex manifold, the biholomorphic map, the germs of the solutions, and the map to the space of each exchange graph. The other ones are statements on the charts, on the solutions of the system and on the gluing, which the proof uses. `S_BR` compares the charts of the paper with those of Bridgeland and Ruddat; it is proved, and it does not assume their Theorem 9.4.

### Geometry paper: Theorem C, the complex structures

Lean: `ClusterFan.Theorem_10_9_c`.

This theorem describes the two complex structures that the statement of Theorem C uses, so that a reader can compare them with the text: the action on `V_ℂ^reg` is free; `V_ℂ^reg` and the quotient are complex manifolds, the quotient is a Hausdorff space with a countable base, and the quotient map is locally biholomorphic; the atlas of the cluster stability space is the set of the printed charts.

### Geometry paper: Theorem C, the system of differential equations

Lean: `ClusterFan.Theorem_10_9_d`.

On a convex open set without mirrors the solutions of the system form a complex vector space of dimension `n`. A solution is determined by its germ and by its first derivative at one point, and each first derivative occurs. The determinant of the first derivatives of a basis is a constant, not zero, times the product of the positive roots.

### Geometry paper: Theorem C, the atlas of Bridgeland and Ruddat

Lean: `ClusterFan.Theorem_10_9_e`.

For each exchange graph that belongs to `W`, the charts of the source, defined by its own rule, exist and form an atlas of a complex manifold on `A.S`, and this complex manifold is isomorphic to `V_ℂ^reg/W`.


### Geometry paper: the theorems for rank at least 3 without a list of types

Lean: `ClusterFan.Uniform_first_level`, `ClusterFan.Uniform_higher_levels`, `ClusterFan.Uniform_polytopes`, `ClusterFan.Uniform_heights`, `ClusterFan.Uniform_sufficiency`, `ClusterFan.Uniform_rigidity_first`, `ClusterFan.Uniform_rigidity_higher`, `ClusterFan.Uniform_test_vector`.

These are further theorems for Theorem A, Theorems 4.1 and 6.2 and Propositions 4.10 and 6.3. All of them have `n ≥ 3`, except the first clauses of `Uniform_rigidity_higher`. The cases are given by the inequality `m(n - 2)(h - 4) ≤ 2` or by the number of the reflections, and not by the names of types.

- `Uniform_first_level` (`m = 1`) says that three properties are equivalent to the inequality: the fan is the face fan of some set `P`, it is the normal fan of some set, and there is a strictly convex function that is linear on the cones. It does not say that `P` is a polytope.
- `Uniform_polytopes` gives the two polytopes for `m = 1` and at most 10 reflections. `Uniform_heights` gives the matrix `N` with a spectral radius less than 2 and one positive vector.
- `Uniform_rigidity_first` says for `m = 1` and more than 10 reflections that each convex function that is linear on the cones is linear, and that no set has the fan as its face fan or normal fan.
- `Uniform_higher_levels` has the two cases for `m ≥ 2`.
- `Uniform_sufficiency` is Proposition 6.3 for `n ≥ 3` only. For each rank the theorem is `Proposition_9_20_a`.

### Geometry paper: Lemma 5.4, the distance test

Lean: `ClusterFan.Distance_test`.

The group has type `A_n` with `n ≥ 1`, and `m ≥ 2`. `H i` is the height at the node `i`, positive and equal at `i` and `n + 1 - i`. `zS m k S` is the vector `ζ^k v_S`. `DistanceRule n m H` is the condition of the lemma: for each linear function `λ` that is at most `H` on these vectors, and for two different vectors at which `λ` is equal to `H`, the distance of the angles satisfies the two printed inequalities. The theorem says that there is exactly one function that is linear on the cones with these heights, and that it is strictly convex. No theorem in the list says that some heights satisfy the condition; the printed proof of Theorem 5.3 shows it for the type `A_3`, and the Lean proof of `Uniform_A3` takes another way.

### Geometry paper: Lemma 6.4, the small diagrams

Lean: `ClusterFan.Small_diagrams`.

For `n ≥ 3`: `nh ≤ 20` holds if and only if `(n - 2)(h - 4) ≤ 2`, and also if and only if the diagram is a path of `r + 2` nodes with simple edges, except the last edge, which has the label `3 + d`, with `r ≥ 1` and `r + d ≤ 2`. The last clause has the printed formulas for `h` and `(n - 2)(h - 4)`.


## Points that need care

- **Numbers.** A name such as `ClusterFan.Theorem_9_17_a` has the number of an earlier version of the text. `PAPERS.tsv` and `CORRESPONDENCE.md` have the present numbers. The names in `PresentNumbers.lean` and at the end of `Separate.lean` have the present numbers too.
- **`m = 1` and `m ≥ 2`.** Many statements that the papers print for all `m ≥ 1` have two Lean theorems, one for `m = 1` and one for `m ≥ 2`, with different definitions of the fan. `Theorem_11_35_c` shows that the fans agree at `m = 1`, and `Cut_spaces_m` shows this for the cut spaces. `Classification` is for all `m ≥ 1`.
- **The direction of the rotation.** In `Twisted_rotations_m` and `Twisted_trace_m` the Lean rotation is the inverse of the printed `R`, and the eigenvalue is `e^(+2πik/(mh+2))`. The two changes cancel, so the statements agree with the printed ones.
- **Exponents.** In some theorems `j` or `k` is a natural number. The rotation has finite order, so this covers all integers.
- **Dimension -1.** The complex `{∅}` has the dimension `-1`, and it counts as the sphere `S^(-1)`. This is the case `s = 0`.
- **Polytopes.** In the statements that a polytope does not exist, `P` is any set, so they are stronger than the printed statements. In the statements that a polytope exists, `IsPolytope0 P` says that `P` is the convex hull of a finite set and has `0` in its interior.
- **Reducible groups.** The main theorems are for irreducible groups. The theorems for Theorems 9.1 and 9.2 of the fan paper (`Reducible_groups`, `Theorem_7_7`) treat products.
- **`Theorem_B_c` and Definition 1.1.** The Lean fan of `m = 1` uses the relation `mixedAdj`, not Definition 1.1 of the fan paper. `Theorem_B_c` says that the two agree. `Linked_pairs` uses Definition 1.1 itself.
- **The copies in `UniformBC`.** The files of `Library/Uniform/` repeat some definitions of `Library/Steps/` in the namespace `UniformBC`. For the 20 copies that the statements use, a script found the same text. `VERIFY-DEFINITIONS-6.md` names the original of each one.
- **Data in the hypotheses.** The theorems of `Library/Uniform/` for `m = 1` hold for each decoration `k`. `Theorem_B_a` says that the weights and a decoration exist. `Test_vector` and `Uniform_test_vector` hold for each matrix with the property `IsNM`; the library proves that there is exactly one for `m ≥ 2` (`Library/Steps/Fussarm.lean`, `NMAT`), and this is not a theorem of the list.
- **Three forms of the matrix `N`.** `SEC9X.IsN`, `FANRHO.IsFanMatrix` and `FUSSARM.IsNM` describe the same matrix. The library proves that the first two agree (`Library/Steps/Fanend.lean`) and that the third at `m = 1` gives the second (`Library/Steps/Fanmone.lean`).
- **Odd levels.** For the reflections at odd `m ≥ 3` Lean does not prove the homotopy Cohen-Macaulay property, and the fan paper does not claim it. `Even_levels_homotopy` is for even `m`.
- **Corollary 8.8 of the geometry paper.** `GINZHAT.stab_quotient_completion` is the corollary, with the complete Ginzburg algebra. `Stab_quotient` has the algebra that is not completed. `Corollary_10_11_a` is an older form that assumes Theorem 9.4 of Bridgeland and Ruddat. In Lean the stability conditions have the support property; that this is the same as "locally finite" for this category is not proved in Lean.
- **Both colourings.** The colouring is a variable. No theorem fixes the colour of a node.

## What has no formal proof, and what Lean cannot check

- Section 10.1 of the fan paper compares the complexes and the maps with earlier definitions. For each `m` the theorem `Section_10_1_complexes` compares the complex with that of Douvropoulos and Josuat-Vergès. For `m = 1` Lean has the comparison with the complex and the maps `R`, `S` and `SR` of Josuat-Vergès: `Remark_5_9_c`, `Remark_5_9_d` and `Remark_5_9_f`, in the entry of Remark 5.15. These theorems use the definitions of the two cited papers as the Lean files write them (`Library/Steps/PrintCmp.lean`, and `P1B.cpfJV`, `P4R61.rJV`, `P1C.sJV`, `P1C.srJV`). Lean cannot check that they are the definitions of those papers. All other Lean statements are about the complexes and the maps as the fan paper defines them.
- The definitions and the three questions of the papers. There is nothing to prove; the last sentence of Question 7.1 of the geometry paper is a claim, and `No_symmetric_polytope` is its theorem.
- One clause of Theorem 9.7 of the fan paper: for `j = 0` the permutation `π` is the identity and `Q = {1,...,r}`. The rank for `j = 0`, as the product over all components, is in `Theorem_7_11`. No theorem states the clause; it is only a step in the proof of `Theorem_7_16_f` (`wform_proof` in `Library/Steps/Rotlinks.lean`).
- The sentences that quote the literature.
