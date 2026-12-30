# Verification guide

- *Cluster parking functions and the doubled cluster fan* (the fan paper)
- *Convex polytopes and cluster stability spaces from doubled cluster fans* (the geometry paper)

This guide says, for the theorems of the two papers, what Lean has proved and how you can check it yourself. It is for release `cluster-fan-v1.5`. The statements and the axiom lists were printed by Lean from the compiled files.

What you must trust, and what you need not:

- **Read these.** The statement of a theorem and the definitions that it uses. Lean cannot tell you if they say what the paper says. The definitions are in the files `VERIFY-DEFINITIONS*.md`, with links from each statement.
- **You need not read the proofs.** Lean checks them. Section 5 has the commands.

| Section | Content |
|---|---|
| 1 | The main theorems: the Main Theorem and Theorems A to D of the fan paper, and Theorems A to C of the geometry paper. Section 1.0 has the eight theorems, each as one statement; the later entries have the 25 Lean theorems for their parts and further forms |
| 2 | The other numbered statements: [`VERIFY-FAN.md`](VERIFY-FAN.md) and [`VERIFY-GEOMETRY.md`](VERIFY-GEOMETRY.md) |
| 3 | The definitions: [`VERIFY-DEFINITIONS.md`](VERIFY-DEFINITIONS.md) for the main theorems (443), and further files for the other statements (1761) |
| 4 | Commit, toolchain and versions |
| 5 | How to repeat the check |
| 6 | What this does not show, with the statements that have no formal proof |

**The two papers are not published yet.** Their DOIs are reserved, and `doi.org` answers "not found" until the papers appear. Until then you can compare the Lean statements with the printed text only as `ClusterFan/CORRESPONDENCE.md` quotes it.

## 1. The main theorems

The Lean files use these conventions. Each entry below uses them without a new explanation.

- **The group.** `cs : CoxeterSystem M W` with `Finite W` and `IsIrreducible M` is a finite irreducible Coxeter group with its simple reflections. Such a group is the same as a finite irreducible reflection group with a choice of a chamber. `B` is the set of the nodes of the diagram, and the rank `n` is `Fintype.card B`. `F18.CoxFactor` packs all of this, with a colouring, into one object `Q`. The node set `B` and the group `W` are types in the lowest universe (`Type`). This loses nothing: each finite Coxeter group is isomorphic to one with such types.
- **The space.** `W` acts on `V`, written `B →₀ ℝ`, by the geometric representation; the simple roots are the basis. A vector of `V_ℂ` is a pair (real part, imaginary part).
- **The colouring.** `χ : Bicolouring cs` divides the nodes into two sets of commuting reflections. It is any such colouring, so the theorems hold for both colourings. `χ.order` is the Coxeter number `h`.
- **Weights.** `IsFundamentalWeights M ω` normalizes `ω` by the form with `⟨α_i, α_i⟩ = 1`. So `(1/2) ω_i` in Lean is the printed `ω_i`.
- **Complexes.** A finite simplicial complex is a finite set `Δ` of finite sets. The empty set is a face. `dim Δ` is one less than the largest number of vertices of a face, so `dim {∅} = -1`. `homology Δ i` is the reduced integral homology, `IsPure Δ` says that all maximal faces have the same dimension, and `IsCM Δ` is the printed definition of Cohen-Macaulay over ℤ (all links, the empty face included).
- **The complex `CPF(W)`** is `cpf cs χ`. A vertex is a pair of an almost positive root and a point of `V`.
- **Orbit complexes.** `orbitC Δ T` (one map) and `orbitS Δ 𝒯` (a set of maps): the vertices are the orbits that are faces, and a set of orbits is a face if its union is a face.
- **Decorations.** `k` with `IsDecoration cs χ k` gives the angle `π k_a/(h+2)` of the ray of each root `a`. It exists; `Theorem_B_a` says this.

Each entry has the same eight parts: the informal statement, the Lean name, the exact Lean statement, the definitions in words, the output of `#print axioms`, the hypotheses, the commit and the toolchain, and the commands. The Lean names have the numbers of an earlier version of the text. Some descriptions of definitions, here and in the files `VERIFY-DEFINITIONS*.md`, also use the statement and formula numbers of an earlier version (Lemma VI.38, Theorem VI.43, formula (10.3) and the like); these are not numbers of the two present papers.

<a id="entry-1-0"></a>
### 1.0 The eight main theorems, each as one statement

If you want to compare the main theorems with the two papers, start here. The file [`ClusterFan/Challenge.lean`](ClusterFan/Challenge.lean) has one proposition for each main theorem. It was written from the printed text, with the definitions of the library. Its comments name the printed clauses, and its first comment lists nine points at which the form differs from the print. `ClusterFan/Solution.lean` proves the eight propositions.

| Printed theorem | Lean statement | Lean theorem | Proof |
|---|---|---|---|
| Main Theorem of the fan paper | `ClusterFan.Challenge.Theorem_Main` | `ClusterFan.Solution.Theorem_Main` | `ClusterFan/MainTheorems/Dihedral.lean` |
| Theorem A of the fan paper | `ClusterFan.Challenge.Theorem_A` | `ClusterFan.Solution.Theorem_A` | `ClusterFan/MainTheorems/SignLaw.lean` |
| Theorem B of the fan paper | `ClusterFan.Challenge.Theorem_B` | `ClusterFan.Solution.Theorem_B` | `ClusterFan/MainTheorems/DoubledFan.lean` |
| Theorem C of the fan paper | `ClusterFan.Challenge.Theorem_C` | `ClusterFan.Solution.Theorem_C` | `ClusterFan/MainTheorems/Reflections.lean` |
| Theorem D of the fan paper | `ClusterFan.Challenge.Theorem_D` | `ClusterFan.Solution.Theorem_D` | `ClusterFan/MainTheorems/Rotations.lean` |
| Theorem A of the geometry paper | `ClusterFan.Challenge.Theorem_GeoA` | `ClusterFan.Solution.Theorem_GeoA` | `ClusterFan/MainTheorems/Polytopes.lean` |
| Theorem B of the geometry paper | `ClusterFan.Challenge.Theorem_GeoB` | `ClusterFan.Solution.Theorem_GeoB` | `ClusterFan/MainTheorems/Homeomorphism.lean` |
| Theorem C of the geometry paper | `ClusterFan.Challenge.Theorem_GeoC` | `ClusterFan.Solution.Theorem_GeoC` | `ClusterFan/MainTheorems/ComplexStructure.lean` |

`ClusterFan.Solution.Colouring_exists` says that each finite irreducible Coxeter system has a two-colouring. The eight theorems are for each colouring, so with it they hold for each finite irreducible reflection group.

The exact statements are the text of `Challenge.lean`; the hash of the folder `ClusterFan` in Section 4 covers this file. The definitions of `Library/` that it uses are in the files `VERIFY-DEFINITIONS*.md`. To see one definition as Lean prints it, use `#print NAME` in the commands below.

**Readers.** Two AI readers, a Claude model and a GPT model, compared the eight statements with the printed theorems. They saw neither the names nor the proofs. Both found that each statement says what the paper prints, and both found all five altered statements that were hidden among the items. The reports are in [`ClusterFan/READERS.md`](ClusterFan/READERS.md). No person has compared the statements.

**Output of `#print axioms`:**

```text
'ClusterFan.Solution.Theorem_Main' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClusterFan.Solution.Theorem_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClusterFan.Solution.Theorem_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClusterFan.Solution.Theorem_C' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClusterFan.Solution.Theorem_D' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClusterFan.Solution.Theorem_GeoA' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClusterFan.Solution.Theorem_GeoB' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClusterFan.Solution.Theorem_GeoC' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClusterFan.Solution.Colouring_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Cited theorems taken as hypotheses: **none**.

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Solution
#print ClusterFan.Challenge.Theorem_GeoA
#print ClusterFan.Challenge.faceFan
#check @ClusterFan.Solution.Theorem_GeoA
#print axioms ClusterFan.Solution.Theorem_GeoA
EOF
lake env lean .lake/look.lean
```

<a id="entry-1-1"></a>
### 1.1 Fan paper: Main Theorem, part (1), homology

**1. Informal statement** (the printed text of the Main Theorem of the fan paper).

> Let $W$ be a finite irreducible reflection group with Coxeter number $h$, let $F$ be an element of the dihedral group generated by $R$ and $S$, and let $w\in W$. The faces $\tau$ of $\CPF(W)$ with $(F\circ w)(\tau)=\tau$, ordered by inclusion, form the face poset of a simplicial complex $K(F,w)$. This complex is pure and homotopy Cohen-Macaulay, and in particular Cohen-Macaulay over $\Z$. The link of each of its faces, the empty face included, is homotopy equivalent to a wedge of spheres of the dimension of the link.
> \begin{enumerate}
> \item Let $F=R^j$ with $j\in\Z$, and let $s\ge0$ be the multiplicity of $e^{-2\pi\ii j/(h+2)}$ as an eigenvalue of $w$. Then $K(F,w)$ has the dimension $s-1$ and is homotopy equivalent to a wedge of $(h+1)^s$ spheres of this dimension. So $\Ht_{s-1}(K(F,w);\Z)$ is a free abelian group of rank $(h+1)^s$.
> \item Let $F$ be a reflection, and let $d=\dim\ker(w^2-1)$. There is a triangulation of the sphere $S^{d-1}$ whose vertex set is the disjoint union of two sets $P_1$ and $P_2$, such that the subcomplexes induced on $P_1$ and on $P_2$ are isomorphic to $K(F,w)$ and to $K(R^{-1}F,w)$. So these two complexes are Alexander dual. The sum of their dimensions is $d-2$.
> \end{enumerate}

**2. Lean theorem.** `ClusterFan.Main_Theorem_a`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean (with the option `pp.funBinderTypes`, which shows the types of bound variables; the commands of part 8 use the standard options, so the layout is different). The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Main_Theorem_a : FANGAPB.MAIN1

def FANGAPB.MAIN1 : Prop :=
∀ (Q : F18.CoxFactor) (j : ℤ) (w : Q.G),
  FANGAPB.PosetIso (F16.cpf Q.cs Q.chi) {FANGAPB.rowZ Q.chi (j, w)} (FANGAPB.KZ Q (j, w)) ∧
    F1.IsComplex (FANGAPB.KZ Q (j, w)) ∧
      F1.IsPure (FANGAPB.KZ Q (j, w)) ∧
        F1.IsCM (FANGAPB.KZ Q (j, w)) ∧
          F1.dim (FANGAPB.KZ Q (j, w)) = ↑(Module.finrank ℂ ↥(FANGAPB.Eig Q.chi (j, w))) - 1 ∧
            Module.Free ℤ (F1.homology (FANGAPB.KZ Q (j, w)) (↑(Module.finrank ℂ ↥(FANGAPB.Eig Q.chi (j, w))) - 1)) ∧
              Module.Finite ℤ
                  (F1.homology (FANGAPB.KZ Q (j, w)) (↑(Module.finrank ℂ ↥(FANGAPB.Eig Q.chi (j, w))) - 1)) ∧
                Module.finrank ℤ
                    (F1.homology (FANGAPB.KZ Q (j, w)) (↑(Module.finrank ℂ ↥(FANGAPB.Eig Q.chi (j, w))) - 1)) =
                  (Q.chi.order + 1) ^ Module.finrank ℂ ↥(FANGAPB.Eig Q.chi (j, w))
```

**4. The definitions, in words.** For each group `Q`, each integer `j` and each `w`: `KZ Q (j, w)` is the complex `K(R^j, w)`, and `Eig Q.chi (j, w)` is the space of the `z` in `V_ℂ` with `w z = e^(-2πij/(h+2)) z`. Its complex dimension is the number `s`. The clauses say, in order: the union of orbits is an isomorphism from the faces of `K` onto the faces `τ` with `R^j(w τ) = τ`; `K` is a simplicial complex; it is pure; it is Cohen-Macaulay over ℤ; its dimension is `s - 1`; its homology in degree `s - 1` is free of rank `(h + 1)^s`. The wedge of spheres is in `Main_Theorem_d`.

The project definitions that the statement names:

- [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains): The chain group `C~_n(Δ; ℤ)`: integer coefficients on the `n`-faces (free with basis the faces).
- [`FANGAPB.Eig`](VERIFY-DEFINITIONS.md#def-fangapb-eig): `{ z ∈ V_ℂ : w z = exp(-2πi j/(h + 2)) z }`, for `p = (j, w)`.
- [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor): Fields: the index type `B` with its `Fintype` / `DecidableEq`, the Coxeter matrix `M`, the group `G` (`Group`, `Finite`), the Coxeter system `cs`, the bicolouring `chi`, and `IsIrreducible M`.
- [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology): Reduced simplicial homology `H~_n(Δ; ℤ)`: the `n`-cycles modulo the `n`-boundaries (written as cycles modulo (boundaries ∩ cycles), which is the same for a complex).
- [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc): the complex space `V_ℂ = ℂ ⊗ V`.
- [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim): The dimension: one less than the largest number of vertices of a face; `dim {∅} = -1`.
- [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm): Cohen–Macaulay over `ℤ` (Reisner's condition with integer coefficients): `Δ` is a complex and for every face `s` of `Δ`, the empty face included, `H~_i(lk s; ℤ) = 0` for every `i < dim lk s`.
- [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx): a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).
- [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex): `Δ` is a finite abstract simplicial complex on `V`: it contains the empty face and every subset of a face is a face.
- [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof): One vertex of an orbit complex: an orbit, given as the finite set `val` of its elements.
- [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder): A linear order on the vertices of `CPF(W)`; the definition of homology needs an order.
- [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure): `Δ` is pure: every facet has dimension `dim Δ`.
- [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf): vertices `(a, y)` with `a ∈ Φ_{≥-1}` and `y ∈ W x_a`; faces `{(a, σ(u) x_a) : a ∈ f}` for `f ∈ Γ` and `u ∈ W` ("compatible root sets with ONE `u`"; `f = ∅` gives the empty face).
- [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces): The faces of dimension `n` (with `n + 1` vertices).
- [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz): The map `R^j ∘ w` on the vertices of `CPF(W)`, for `p = (j, w)` with `j ∈ ℤ`; `R` is the printed rotation (`Rx χ`).
- [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder): A linear order on the vertices of an orbit complex; the definition of homology needs an order.
- [`FANGAPB.PosetIso`](VERIFY-DEFINITIONS.md#def-fangapb-posetiso): The union of the atoms is an isomorphism from the face poset of `K` onto the poset of the faces `τ` of `X` with `T(τ) = τ` for all `T ∈ 𝒯`.
- [`FANGAPB.KZ`](VERIFY-DEFINITIONS.md#def-fangapb-kz): `Orb_T(CPF(W))` for `T = R^j ∘ w`, `p = (j, w)`.
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd): The boundary map `C~_m(Δ; ℤ) → C~_n(Δ; ℤ)` (used with `m = n + 1`).

**5. Output of `#print axioms`:**

```text
'ClusterFan.Main_Theorem_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Main_Theorem_a
#print FANGAPB.MAIN1
#print axioms ClusterFan.Main_Theorem_a
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fangapb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-2"></a>
### 1.2 Fan paper: Main Theorem, part (2), reflections

**1. Informal statement.** The printed text is in entry 1.1. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Main_Theorem_b`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Main_Theorem_b : REFLX.MAIN2

def REFLX.MAIN2 : Prop :=
∀ (Q : F18.CoxFactor),
  ∃ (R : Equiv.Perm (REFLX.Vt Q)) (S : Equiv.Perm (REFLX.Vt Q)),
    (∀ (v : REFLX.Vt Q), ↑(R v) = F16.Rx Q.chi ↑v) ∧
      (∀ (v : REFLX.Vt Q), ↑(S v) = F16.Sx Q.chi ↑v) ∧
        ∀ F ∈ Subgroup.closure {R, S},
          F ∉ Subgroup.zpowers R →
            ∀ (w : Q.G) (d : ℕ),
              d = Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation Q.cs) w ^ 2 - 1).ker →
                (∃ (V : Type) (x : LinearOrder V) (Δ : Finset (Finset V)) (P₁ : Finset V) (P₂ : Finset V),
                    F1.IsComplex Δ ∧
                      Nonempty (↑(P5C511S.Realization Δ) ≃ₜ ↑(Metric.sphere 0 1)) ∧
                        Disjoint P₁ P₂ ∧
                          F16.verts Δ = P₁ ∪ P₂ ∧
                            F16.SimpIso (F1.induced Δ P₁) (REFLX.KF Q F w) ∧
                              F16.SimpIso (F1.induced Δ P₂) (REFLX.KF Q (R⁻¹ * F) w)) ∧
                  (∀ (i : ℤ),
                      Nonempty
                        (F1.homology (REFLX.KF Q F w) i ≃ₗ[ℤ] F1.cohomology (REFLX.KF Q (R⁻¹ * F) w) (↑d - 2 - i))) ∧
                    (F1.IsPure (REFLX.KF Q F w) ∧ F1.IsCM (REFLX.KF Q F w)) ∧
                      (F1.IsPure (REFLX.KF Q (R⁻¹ * F) w) ∧ F1.IsCM (REFLX.KF Q (R⁻¹ * F) w)) ∧
                        F1.dim (REFLX.KF Q F w) + F1.dim (REFLX.KF Q (R⁻¹ * F) w) = ↑d - 2 ∧
                          (∀ (u : REFLX.Vt Q),
                              ∃ (h : F16.act Q.cs w ↑u ∈ F16.verts (F16.cpf Q.cs Q.chi)),
                                REFLX.mp Q F w ↑u = ↑(F ⟨F16.act Q.cs w ↑u, h⟩)) ∧
                            Finset.image (fun (A : Finset (F16.AtomOf (F16.CPFVtx Q.B))) ↦ A.biUnion F16.AtomOf.val)
                                  (REFLX.KF Q F w) =
                                {τ ∈ F16.cpf Q.cs Q.chi | Finset.image (REFLX.mp Q F w) τ = τ} ∧
                              ∀ A ∈ REFLX.KF Q F w,
                                ∀ A' ∈ REFLX.KF Q F w, A ⊆ A' ↔ A.biUnion F16.AtomOf.val ⊆ A'.biUnion F16.AtomOf.val
```

**4. The definitions, in words.** `R` and `S` are the two printed maps, as permutations of the vertices. `F` is an element of the group that they generate and not a power of `R`, so it is a reflection. `d` is the dimension of the kernel of `w² - 1`. The clauses give: a triangulated sphere (its realization is homeomorphic to the unit sphere) with two disjoint sets of vertices `P₁`, `P₂` that are all vertices, and induced complexes isomorphic to `K(F, w)` and `K(R⁻¹F, w)`; the duality of homology and cohomology in the degrees `i` and `d - 2 - i`; purity and the Cohen-Macaulay property of both complexes; the sum of the dimensions; and the description of the faces of `K(F, w)` as the faces `τ` with `F(w τ) = τ`.

The project definitions that the statement names:

- [`F1.cohomology`](VERIFY-DEFINITIONS.md#def-f1-cohomology): Reduced simplicial cohomology `H~^n(Δ; ℤ)`: the `n`-cocycles modulo the `n`-coboundaries.
- [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains): The chain group `C~_n(Δ; ℤ)`: integer coefficients on the `n`-faces (free with basis the faces).
- [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor): Fields: the index type `B` with its `Fintype` / `DecidableEq`, the Coxeter matrix `M`, the group `G` (`Group`, `Finite`), the Coxeter system `cs`, the bicolouring `chi`, and `IsIrreducible M`.
- [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology): Reduced simplicial homology `H~_n(Δ; ℤ)`: the `n`-cycles modulo the `n`-boundaries (written as cycles modulo (boundaries ∩ cycles), which is the same for a complex).
- [`REFLX.Vt`](VERIFY-DEFINITIONS.md#def-reflx-vt): The type of the vertices of `CPF(W)`.
- [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts): The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`.
- [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx): 6.1: `S(f, wW_f) = (Sf, wW_f λ_f)`; on the vertex `(a, σ(u) x_a)`: `(S a, σ(u λ_{a}) x_{S a})`.
- [`F16.SimpIso`](VERIFY-DEFINITIONS.md#def-f16-simpiso): `X ≅ Y`: there is a simplicial isomorphism from `X` to `Y` (the vertex types may differ).
- [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim): The dimension: one less than the largest number of vertices of a face; `dim {∅} = -1`.
- [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm): Cohen–Macaulay over `ℤ` (Reisner's condition with integer coefficients): `Δ` is a complex and for every face `s` of `Δ`, the empty face included, `H~_i(lk s; ℤ) = 0` for every `i < dim lk s`.
- [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx): a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).
- [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx): `R(f, wW_f) = (Rf, wW_f κ_f)`; on the vertex `(a, σ(u) x_a)` (the face `f = {a}`, `u` chosen): `(R a, σ(u κ_{a}) x_{R a})`.
- [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex): `Δ` is a finite abstract simplicial complex on `V`: it contains the empty face and every subset of a face is a face.
- [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof): One vertex of an orbit complex: an orbit, given as the finite set `val` of its elements.
- [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains): The cochain group `C~^n(Δ; ℤ) = Hom_ℤ(C~_n(Δ; ℤ), ℤ)`.
- [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder): A linear order on the vertices of `CPF(W)`; the definition of homology needs an order.
- [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act): `u'.(a, y) = (a, σ(u') y)`.
- [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure): `Δ` is pure: every facet has dimension `dim Δ`.
- [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation): The standard geometric representation of a Coxeter system: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.
- [`REFLX.KF`](VERIFY-DEFINITIONS.md#def-reflx-kf): `K(F, w)`: the orbit complex of the map `F ∘ w` on `CPF(W)`.
- [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf): vertices `(a, y)` with `a ∈ Φ_{≥-1}` and `y ∈ W x_a`; faces `{(a, σ(u) x_a) : a ∈ f}` for `f ∈ Γ` and `u ∈ W` ("compatible root sets with ONE `u`"; `f = ∅` gives the empty face).
- [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces): The faces of dimension `n` (with `n + 1` vertices).
- [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder): A linear order on the vertices of an orbit complex; the definition of homology needs an order.
- [`P5C511S.Realization`](VERIFY-DEFINITIONS.md#def-p5c511s-realization): The geometric realization of a finite complex: the points of `A → ℝ` with non-negative coordinates, supported in a face, adding up to 1 over it.
- [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced): The induced (full) subcomplex `Δ[A] = {s ∈ Δ : s ⊆ A}`.
- [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd): The coboundary `C~^n → C~^m` (used with `m = n + 1`): the transpose `φ ↦ φ ∘ ∂` of the boundary `C~_m → C~_n`.
- [`REFLX.mp`](VERIFY-DEFINITIONS.md#def-reflx-mp): The map `F ∘ w` of the vertices of `CPF(W)`, for a permutation `F` of these vertices.
- [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd): The boundary map `C~_m(Δ; ℤ) → C~_n(Δ; ℤ)` (used with `m = n + 1`).

**5. Output of `#print axioms`:**

```text
'ClusterFan.Main_Theorem_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Main_Theorem_b
#print REFLX.MAIN2
#print axioms ClusterFan.Main_Theorem_b
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Reflx.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-3"></a>
### 1.3 Fan paper: Main Theorem, first paragraph

**1. Informal statement.** The printed text is in entry 1.1. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Main_Theorem_c`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Main_Theorem_c : FANDIH.UNIT_FANDIH

def FANDIH.UNIT_FANDIH : Prop :=
∀ (Q : F18.CoxFactor),
  ∀ F ∈ Submonoid.closure {F16.Rx Q.chi, F16.Sx Q.chi},
    ∀ (w : Q.G),
      F1.IsPure (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v)) ∧
        F1.IsCM (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v)) ∧
          Finset.image (fun (A : Finset (F16.AtomOf (F16.CPFVtx Q.B))) ↦ A.biUnion F16.AtomOf.val)
                (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v)) =
              {τ ∈ F16.cpf Q.cs Q.chi | Finset.image (fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v)) τ = τ} ∧
            ∀ A ∈ F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v),
              ∀ A' ∈ F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v),
                A ⊆ A' ↔ A.biUnion F16.AtomOf.val ⊆ A'.biUnion F16.AtomOf.val
```

**4. The definitions, in words.** `F` is any product of the maps `R` and `S`. As both maps have finite order, these are all elements of the dihedral group. The complex `orbitC (cpf …) (F ∘ w)` is pure and Cohen-Macaulay over ℤ, and the union of orbits is an isomorphism from its faces onto the faces `τ` with `F(w τ) = τ`.

The project definitions that the statement names:

- [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor): Fields: the index type `B` with its `Fintype` / `DecidableEq`, the Coxeter matrix `M`, the group `G` (`Group`, `Finite`), the Coxeter system `cs`, the bicolouring `chi`, and `IsIrreducible M`.
- [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx): 6.1: `S(f, wW_f) = (Sf, wW_f λ_f)`; on the vertex `(a, σ(u) x_a)`: `(S a, σ(u λ_{a}) x_{S a})`.
- [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm): Cohen–Macaulay over `ℤ` (Reisner's condition with integer coefficients): `Δ` is a complex and for every face `s` of `Δ`, the empty face included, `H~_i(lk s; ℤ) = 0` for every `i < dim lk s`.
- [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx): a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).
- [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx): `R(f, wW_f) = (Rf, wW_f κ_f)`; on the vertex `(a, σ(u) x_a)` (the face `f = {a}`, `u` chosen): `(R a, σ(u κ_{a}) x_{R a})`.
- [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof): One vertex of an orbit complex: an orbit, given as the finite set `val` of its elements.
- [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder): A linear order on the vertices of `CPF(W)`; the definition of homology needs an order.
- [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act): `u'.(a, y) = (a, σ(u') y)`.
- [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure): `Δ` is pure: every facet has dimension `dim Δ`.
- [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf): vertices `(a, y)` with `a ∈ Φ_{≥-1}` and `y ∈ W x_a`; faces `{(a, σ(u) x_a) : a ∈ f}` for `f ∈ Γ` and `u ∈ W` ("compatible root sets with ONE `u`"; `f = ∅` gives the empty face).
- [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc)
- [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder): A linear order on the vertices of an orbit complex; the definition of homology needs an order.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Main_Theorem_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F ∈ Submonoid.closure {F16.Rx Q.chi, F16.Sx Q.chi}`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Main_Theorem_c
#print FANDIH.UNIT_FANDIH
#print axioms ClusterFan.Main_Theorem_c
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fandih.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-4"></a>
### 1.4 Fan paper: Main Theorem, first paragraph, the homotopy property

**1. Informal statement.** The printed text is in entry 1.1. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Dihedral_homotopy`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Dihedral_homotopy : REFLH.DIHH

def REFLH.DIHH : Prop :=
∀ (Q : F18.CoxFactor),
  ∀ F ∈ Submonoid.closure {F16.Rx Q.chi, F16.Sx Q.chi},
    ∀ (w : Q.G),
      REFLH.HCMW (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v))
          (F1.dim (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v)) + 1) ∧
        Finset.image (fun (A : Finset (F16.AtomOf (F16.CPFVtx Q.B))) ↦ A.biUnion F16.AtomOf.val)
              (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v)) =
            {τ ∈ F16.cpf Q.cs Q.chi | Finset.image (fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v)) τ = τ} ∧
          ∀ A ∈ F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v),
            ∀ A' ∈ F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v),
              A ⊆ A' ↔ A.biUnion F16.AtomOf.val ⊆ A'.biUnion F16.AtomOf.val
```

**4. The definitions, in words.** `F` is any product of the maps `R` and `S`, so any element of the dihedral group. `HCMW K n` says of a complex `K`: it is pure of dimension `n - 1`, Cohen-Macaulay over ℤ and homotopy Cohen-Macaulay, and the link of each face `A`, the empty face included, has the dimension `n - |A| - 1` and is homotopy equivalent to a wedge of spheres of this dimension; their number is the absolute value of the reduced Euler characteristic of the link. A wedge of no spheres is a point. The other clauses describe the faces as in `Main_Theorem_c`.

The project definitions that the statement names:

- [`REFLH.HCMW`](VERIFY-DEFINITIONS.md#def-reflh-hcmw): `K` is pure of dimension `n - 1`, Cohen-Macaulay over `ℤ` and homotopy Cohen-Macaulay; and for each face `A` of `K` the link of `A` has dimension `n - |A| - 1` and is homotopy equivalent to a wedge of `|χ~(lk A)|` spheres of this dimension.
- [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor): Fields: the index type `B` with its `Fintype` / `DecidableEq`, the Coxeter matrix `M`, the group `G` (`Group`, `Finite`), the Coxeter system `cs`, the bicolouring `chi`, and `IsIrreducible M`.
- [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx): 6.1: `S(f, wW_f) = (Sf, wW_f λ_f)`; on the vertex `(a, σ(u) x_a)`: `(S a, σ(u λ_{a}) x_{S a})`.
- [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim): The dimension: one less than the largest number of vertices of a face; `dim {∅} = -1`.
- [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx): a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).
- [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx): `R(f, wW_f) = (Rf, wW_f κ_f)`; on the vertex `(a, σ(u) x_a)` (the face `f = {a}`, `u` chosen): `(R a, σ(u κ_{a}) x_{R a})`.
- [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof): One vertex of an orbit complex: an orbit, given as the finite set `val` of its elements.
- [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder): A linear order on the vertices of `CPF(W)`; the definition of homology needs an order.
- [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act): `u'.(a, y) = (a, σ(u') y)`.
- [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf): vertices `(a, y)` with `a ∈ Φ_{≥-1}` and `y ∈ W x_a`; faces `{(a, σ(u) x_a) : a ∈ f}` for `f ∈ Γ` and `u ∈ W` ("compatible root sets with ONE `u`"; `f = ∅` gives the empty face).
- [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc)
- [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder): A linear order on the vertices of an orbit complex; the definition of homology needs an order.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Dihedral_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F ∈ Submonoid.closure {F16.Rx Q.chi, F16.Sx Q.chi}`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Dihedral_homotopy
#print REFLH.DIHH
#print axioms ClusterFan.Dihedral_homotopy
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Reflhcm.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-5"></a>
### 1.5 Fan paper: Main Theorem, part (1), and Theorem D (1), (2): the homotopy type

**1. Informal statement.** The printed text is in entry 1.1. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Main_Theorem_d` and `ClusterFan.Theorem_D_b`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_D_b : ROTHTY.ROWS

theorem ClusterFan.Main_Theorem_d : ROTHTY.ROWS

def ROTHTY.ROWS : Prop :=
∀ (Q : F18.CoxFactor) (D : Set Q.G) (H : Set (ℕ × Q.G)),
  ROTHTY.WEDGES (ROTCM.orbitS (ROTCM.cpfOn Q.cs Q.chi (ROTCM.fixSet Q.cs D)) (ROTCM.rowT Q.chi '' H))
    (Module.finrank ℂ ↥(ROTHOM.EF Q D H)) Q.chi.order
```

**4. The definitions, in words.** The two Lean theorems have the same statement. `H` is a set of pairs `(j, w)` with `j ≥ 0`, and `D` is a set of elements of `W`. The complex is the orbit complex of the maps `R^j ∘ w` on the part of `CPF(W)` over the common fixed space of `D`. For `D = ∅` this is the whole complex. `EF Q D H` is the common eigenspace, and `s` is its complex dimension. `WEDGES K s h` has three clauses: the realization of `K` is homotopy equivalent to a wedge of `(h + 1)^s` spheres of dimension `s - 1`; the link of each face `σ` has the dimension `s - |σ| - 1` and is homotopy equivalent to a wedge of spheres of this dimension; and `K` is homotopy Cohen-Macaulay. As `R^(h+2) = 1`, the condition `j ≥ 0` loses nothing.

The project definitions that the statement names:

- [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor): Fields: the index type `B` with its `Fintype` / `DecidableEq`, the Coxeter matrix `M`, the group `G` (`Group`, `Finite`), the Coxeter system `cs`, the bicolouring `chi`, and `IsIrreducible M`.
- [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc): the complex space `V_ℂ = ℂ ⊗ V`.
- [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt): the vertex map `R^j ∘ u` of `CPF(W)`, for `p = (j, u)`.
- [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx): a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).
- [`ROTHOM.EF`](VERIFY-DEFINITIONS.md#def-rothom-ef): the common fixed space in `V_ℂ` of a set `D ⊆ W` and of a set `H` of pairs: `g x = x` for `g ∈ D` and `ζ^(2 j) u x = x` for `(j, u) ∈ H`.
- [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof): One vertex of an orbit complex: an orbit, given as the finite set `val` of its elements.
- [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder): A linear order on the vertices of `CPF(W)`; the definition of homology needs an order.
- [`ROTHTY.WEDGES`](VERIFY-DEFINITIONS.md#def-rothty-wedges): The claim on the homotopy type of a finite simplicial complex `K`, for the numbers `s` and `N`.
- [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset): the points of `V` that every element of `D` fixes.
- [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder): A linear order on the vertices of an orbit complex; the definition of homology needs an order.
- [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon): the part of `CPF(W)` over a subspace `Y` of `V`: the faces with all points in `Y`.
- [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits): The orbit complex of `Y` under `𝒯`: the vertices are the atoms, and a set of atoms is a face if and only if its union is a face of `Y`.
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Main_Theorem_d' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClusterFan.Theorem_D_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Main_Theorem_d
#check @ClusterFan.Theorem_D_b
#print ROTHTY.ROWS
#print axioms ClusterFan.Main_Theorem_d
#print axioms ClusterFan.Theorem_D_b
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Rothty.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-6"></a>
### 1.6 Fan paper: Theorem A, the sign law

**1. Informal statement** (the printed text of Theorem A of the fan paper).

> Let $C$ and $D$ be clusters. Then $\det(G_{ab})\neq0$, and for every real $\theta$ with $0<\theta<\pi/(h+1)$ the determinant
> \[
> \det\bigl(\sin(\theta E_{ab})\,G_{ab}\bigr)_{a\in C,\,b\in D}
> \]
> is not zero and has the sign of $\det(G_{ab})$. For every $W$ there is a pair $(C,D)$ for which the determinant is zero at $\theta=\pi/(h+1)$.

**2. Lean theorem.** `ClusterFan.Theorem_A`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_A : FANDET.UNIT_FANDET

def FANDET.UNIT_FANDET : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (C : Finset (B →₀ ℝ)),
          F74.IsCluster χ C → ∃ (a : B → B →₀ ℝ), FANDET.Lists χ a ∧ Finset.image a Finset.univ = C) ∧
        (∀ (a a' : B → B →₀ ℝ),
            FANDET.Lists χ a → FANDET.Lists χ a' → ∃! G : Matrix B B ℝ, FANDET.IsWindow χ a a' G) ∧
          (∀ (a a' : B → B →₀ ℝ),
              FANDET.Lists χ a →
                FANDET.Lists χ a' →
                  ∀ (G : Matrix B B ℝ),
                    FANDET.IsWindow χ a a' G →
                      G.det ≠ 0 ∧
                        (∀ (i j : B), G i j ≠ 0 → 1 ≤ FANDET.E χ a a' i j ∧ FANDET.E χ a a' i j ≤ ↑χ.order + 1) ∧
                          (∀ (θ : ℝ),
                              0 < θ →
                                θ < Real.pi / (↑χ.order + 1) →
                                  (FANDET.sinM χ a a' G θ).det ≠ 0 ∧
                                    SignType.sign (FANDET.sinM χ a a' G θ).det = SignType.sign G.det) ∧
                            SignType.sign G.det = FANDET.ori a * FANDET.ori a' ∧
                              FANDET.ori a ≠ 0 ∧ FANDET.ori a' ≠ 0) ∧
            ∃ (a : B → B →₀ ℝ) (a' : B → B →₀ ℝ) (G : Matrix B B ℝ),
              FANDET.Lists χ a ∧
                FANDET.Lists χ a' ∧
                  FANDET.IsWindow χ a a' G ∧
                    (∀ (θ : ℝ), (FANDET.sinM χ a a' G θ).det = (-Real.sin ((↑χ.order + 1) * θ)) ^ Fintype.card B) ∧
                      (FANDET.sinM χ a a' G (Real.pi / (↑χ.order + 1))).det = 0
```

**4. The definitions, in words.** A cluster is given by a list `a` of its roots, with the nodes of the diagram as index set (`Lists χ a`). `IsWindow χ a a' G` says that `G` is the matrix `(G_ab)` of the pair, and `E χ a a'` is the matrix of the numbers `E_ab`. `sinM χ a a' G θ` is the matrix `sin(θ E_ab) G_ab`. The clauses give: each cluster has such a list; `G` exists and is unique; `det G ≠ 0`; `1 ≤ E_ab ≤ h + 1` if `G_ab ≠ 0`; for `0 < θ < π/(h+1)` the determinant is not zero and has the sign of `det G`; this sign is the product of the orientations of the two clusters; and there is a pair for which the determinant is `(-sin((h+1)θ))^n`, so it is zero at `π/(h+1)`. The sentence on the orientations is Theorem 3.16 of the paper; Theorem A does not print it.

The project definitions that the statement names:

- [`FANDET.Lists`](VERIFY-DEFINITIONS.md#def-fandet-lists): `a` lists a cluster (each label once), with the nodes as index set: every cluster has as many labels as there are nodes.
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`FANDET.E`](VERIFY-DEFINITIONS.md#def-fandet-e): The time difference `E i j` of the printed text.
- [`FANDET.ori`](VERIFY-DEFINITIONS.md#def-fandet-ori): The orientation of a listed cluster: the sign of the determinant of its roots in the basis of the simple roots.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F74.IsCluster`](VERIFY-DEFINITIONS.md#def-f74-iscluster): A cluster:
- [`FANDET.sinM`](VERIFY-DEFINITIONS.md#def-fandet-sinm): The matrix `(sin(θ E i j) G i j)`.
- [`FANDET.IsWindow`](VERIFY-DEFINITIONS.md#def-fandet-iswindow): `G` is the window matrix of the pair of clusters listed by `a` (rows) and `a'` (columns): the root `a' j` is the combination, with the coefficients `G i j`, of the lifts of the labels `a i` in the window that ends one step after `a' j`.
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_A' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_A
#print FANDET.UNIT_FANDET
#print axioms ClusterFan.Theorem_A
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fandet.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-7"></a>
### 1.7 Fan paper: Theorem B, parts (1) and (2)

**1. Informal statement** (the printed text of Theorem B of the fan paper).

> Let $W$ be a finite irreducible reflection group of rank $n$.
> \begin{enumerate}
> \item $\Fan$ is a complete simplicial fan in $\VC\cong\R^{2n}$, with $|W|\Cat(W)^2$ maximal cones, where $\Cat(W)$ is the number of clusters. The vectors $\rho_1(v)$ and $\rho_2(v)$ span pairwise different rays, and each of these rays is a cone of $\Fan$.
> \item Let $A$ be a set of vertices of $\CPF(W)$. For $\nu=1$ and for $\nu=2$, the vectors $\rho_\nu(v)$, $v\in A$, span a cone of $\Fan$ if and only if $A$ is a face of $\CPF(W)$.
> \item $\Fan$ is invariant under the maps $z\mapsto wz$, $w\in W$, under $z\mapsto\zeta z$ and under $z\mapsto\overline z$.
> \end{enumerate}

**2. Lean theorem.** `ClusterFan.Theorem_B_a`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_B_a : FANCOUNT.UNIT_FANCOUNT

def FANCOUNT.UNIT_FANCOUNT : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∃ (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsFundamentalWeights M ω ∧ F74.IsDecoration cs χ k) ∧
        ∀ (ω : B → B →₀ ℝ),
          F74.IsFundamentalWeights M ω →
            ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
              F74.IsDecoration cs χ k →
                F74.IsCompleteFan ⊤ (F74.xiRay χ k) (F74.Xi cs χ ω k) ∧
                  ((∀ c ∈ F1.facets (F74.Xi cs χ ω k), c.card = 2 * Fintype.card B) ∧
                      (F1.facets (F74.Xi cs χ ω k)).card = Nat.card W * FANCOUNT.Cat χ ^ 2) ∧
                    ((∀ c ∈ F74.Xi cs χ ω k,
                          ∀ c' ∈ F74.Xi cs χ ω k,
                            F74.coneOf (F74.xiRay χ k) c = F74.coneOf (F74.xiRay χ k) c' → c = c') ∧
                        {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                              ∃ c ∈ F1.facets (F74.Xi cs χ ω k), K = F74.coneOf (F74.xiRay χ k) c}.ncard =
                          Nat.card W * FANCOUNT.Cat χ ^ 2) ∧
                      ((∀ (b : Bool), ∀ v ∈ F16.verts (F16.cpf cs χ), {{ half := b, vtx := v }} ∈ F74.Xi cs χ ω k) ∧
                          ∀ (v v' : F74.XiVtx B),
                            v.vtx ∈ F16.verts (F16.cpf cs χ) →
                              v'.vtx ∈ F16.verts (F16.cpf cs χ) →
                                v ≠ v' → ∀ (t : ℝ), 0 < t → F74.xiRay χ k v ≠ t • F74.xiRay χ k v') ∧
                        ∀ (b : Bool),
                          ∀ A ⊆ F16.verts (F16.cpf cs χ),
                            (∃ c ∈ F74.Xi cs χ ω k,
                                F74.coneOf (F74.xiRay χ k) (Finset.image (F74.XiVtx.mk b) A) =
                                  F74.coneOf (F74.xiRay χ k) c) ↔
                              A ∈ F16.cpf cs χ
```

**4. The definitions, in words.** `Xi cs χ ω k` is the fan, given by the sets of rays of its cones, and `xiRay χ k` gives the vector of each ray. `IsCompleteFan ⊤ …` says that the rays of a cone are linearly independent, two cones meet in the cone over their common rays, and each vector is in a cone. The other clauses say: each maximal cone has `2n` rays; there are `|W| Cat(W)²` maximal cones, counted as sets of rays and as sets of vectors; the vectors `ρ_1(v)`, `ρ_2(v)` span pairwise different rays, and each is a cone; and `ρ_ν(v)`, `v ∈ A`, span a cone if and only if `A` is a face of `CPF(W)`.

The project definitions that the statement names:

- [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder): A linear order on `XiVtx B` (any would do).
- [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx): a vertex `vtx` of `X = CPF(W)` in the copy `X+` (`half = false`, placed at `Φ(v) = ζ(a) y`) or `X-` (`half = true`, placed at `ν Φ(v)`, one half step on).
- [`FANCOUNT.Cat`](VERIFY-DEFINITIONS.md#def-fancount-cat): `Cat(W)`: the number of clusters.
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray): `V ⊗ ℂ = V × V` (real part, imaginary part); the vertex `(half, (a, y))` goes to `exp(iθ) y = (cos θ • y, sin θ • y)`, `θ = xiAngle`.
- [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts): The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`.
- [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights): `ω` is the family of the fundamental weights: `ω i` has the product 1 with the simple root `α_i` and the product 0 with the other simple roots, for the form with `⟨α_i, α_i⟩ = 1`.
- [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan): every ray of a cone lies in `E`; the rays of a cone are linearly independent; two cones meet in the cone over their common generators; every point of `E` lies in a cone.
- [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx): a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).
- [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof): The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations.
- [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder): A linear order on the vertices of `CPF(W)`; the definition of homology needs an order.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf): vertices `(a, y)` with `a ∈ Φ_{≥-1}` and `y ∈ W x_a`; faces `{(a, σ(u) x_a) : a ∈ f}` for `f ∈ Γ` and `u ∈ W` ("compatible root sets with ONE `u`"; `f = ∅` gives the empty face).
- [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration): `k a` gives the angle `π k_a/(h+2)` of the ray of the almost positive root `a`. The conditions fix `k` at the start (`0` at `-α_i` for a node `i` of the first colour, `1` at `α_j` for a node `j` of the second colour) and say how `k` changes under the rotation `R` (`k + 2`) and under the reflection `S` (`-k`), with a half turn when the vector changes its sign. The values at other vectors are not used.
- [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi): The simplicial complex of the doubled cluster fan `Fan(W)`: its facets are the unions of a facet of the first copy of `CPF(W)` and a facet of the second copy, such that each vertex of the one is joined to each vertex of the other (`mixedAdj`); its faces are all subsets of these facets.
- [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets): The facets: the faces contained in no other face.
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_B_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_B_a
#print FANCOUNT.UNIT_FANCOUNT
#print axioms ClusterFan.Theorem_B_a
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fancount.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-8"></a>
### 1.8 Fan paper: Theorem B, the vertices and facets by places

**1. Informal statement.** The printed text is in entry 1.7. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Theorem_B_b`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_B_b : FANPAIRS.CLASSES

def FANPAIRS.CLASSES : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (a : B → B →₀ ℝ),
          FANCHAR.Lists χ a →
            ∀ (s : ℤ),
              ∃ (c : W),
                (∀ (v : B →₀ ℝ), ((F16.CoxeterSystem.geometricRepresentation cs) c) v = FANTRUNC.CR χ a s v) ∧
                  ∀ (g : W), FANPAIRS.vset χ a g s = FANPAIRS.vset χ a (g * c) (s + 1)) ∧
        ((∀ (v : F16.CPFVtx B),
              v ∈ F16.verts (F16.cpf cs χ) ↔
                ∃ b ∈ F16.aPos cs,
                  ∃ (m : ℤ) (g : W),
                    v =
                      FANPAIRS.cls b m
                        (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANCHAR.lft χ m (F16.xv χ b)))) ∧
            (∀ (b b' y y' : B →₀ ℝ) (m m' : ℤ),
                FANPAIRS.cls b m y = FANPAIRS.cls b' m' y' ↔ b = b' ∧ y' = (-1) ^ (m' - m) • y) ∧
              ∀ (s : ℤ) (F : Finset (F16.CPFVtx B)),
                F ∈ F1.facets (F16.cpf cs χ) ↔
                  ∃ (a : B → B →₀ ℝ) (g : W), FANCHAR.Lists χ a ∧ ↑F = FANPAIRS.vset χ a g s) ∧
          ∀ (a a' : B → B →₀ ℝ),
            FANCHAR.Lists χ a →
              FANCHAR.Lists χ a' →
                ∀ (g g' : W) (s : ℤ),
                  FANPAIRS.vset χ a g s = FANPAIRS.vset χ a' g' s →
                    Finset.image a Finset.univ = Finset.image a' Finset.univ ∧ g = g'
```

**4. The definitions, in words.** This theorem joins two descriptions of `CPF(W)`: by almost positive roots, as in the definition `cpf`, and by places, as in the text. It says which pairs are vertices, when two places give the same vertex, that the facets are the sets `{[x; g l_x]}` for a cluster and an element `g`, and that the cluster and `g` are determined by the facet.

The project definitions that the statement names:

- [`FANPAIRS.vset`](VERIFY-DEFINITIONS.md#def-fanpairs-vset): The set `[C, g]_s` of the classes `[a; g l_a]` for the lifts `a` of the cluster `C` (listed by `a`) with times in `[s, s+h+1]`.
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts): The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`.
- [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx): a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).
- [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos): the positive roots `σ(u) α_i` (`u ∈ W`, `i ∈ B`) with every coefficient `≥ 0`, as a `Finset`: the image of the finite set `W × B`, filtered, union the image of `B`.
- [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft): The root of the lift number `m` of the label `v`: `(-γ)^m v`, with the Coxeter element `γ` of the bipartite sequence.
- [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder): A linear order on the vertices of `CPF(W)`; the definition of homology needs an order.
- [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation): The standard geometric representation of a Coxeter system: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.
- [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists): `a` lists a cluster (each label once), with the nodes as index set.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf): vertices `(a, y)` with `a ∈ Φ_{≥-1}` and `y ∈ W x_a`; faces `{(a, σ(u) x_a) : a ∈ f}` for `f ∈ Γ` and `u ∈ W` ("compatible root sets with ONE `u`"; `f = ∅` gives the empty face).
- [`FANTRUNC.CR`](VERIFY-DEFINITIONS.md#def-fantrunc-cr): `C_p`: the product of the reflections in the roots of the lifts of the cluster listed by `a` at the time `p` (these roots are pairwise orthogonal).
- [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv): a solution `x` of `x - c x = a`, chosen by `Classical.epsilon`.
- [`FANPAIRS.cls`](VERIFY-DEFINITIONS.md#def-fanpairs-cls): The class `[x; y]` of a place `x` over the label `b` with the lift number `m` and a vector `y`: the pair (label, `(-1)^m y`).
- [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets): The facets: the faces contained in no other face.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_B_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_B_b
#print FANPAIRS.CLASSES
#print axioms ClusterFan.Theorem_B_b
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fanpairs.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-9"></a>
### 1.9 Fan paper: Theorem B, the linked pairs

**1. Informal statement.** The printed text is in entry 1.7. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Theorem_B_c`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_B_c : FANLINK.UNIT_FANLINK

def FANLINK.UNIT_FANLINK : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ a ∈ F16.aPos cs,
              ∀ b ∈ F16.aPos cs,
                (∀ (m : ℤ),
                    ∃ (n : ℤ),
                      -1 ≤ FANLINK.time χ b n - FANLINK.time χ a m ∧
                        FANLINK.time χ b n - FANLINK.time χ a m ≤ ↑χ.order + 1) ∧
                  ∀ (y y' : B →₀ ℝ),
                    (∃ (g : W), y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (F16.xv χ a)) →
                      (∃ (g : W), y' = ((F16.CoxeterSystem.geometricRepresentation cs) g) (F16.xv χ b)) →
                        ∀ (m n : ℤ),
                          -1 ≤ FANLINK.time χ b n - FANLINK.time χ a m →
                            FANLINK.time χ b n - FANLINK.time χ a m ≤ ↑χ.order + 1 →
                              (F74.mixedAdj cs χ ω k { root := a, pt := y } { root := b, pt := y' } ↔
                                ∃ (g : W),
                                  ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANLINK.lft χ m (F16.xv χ a)) =
                                      (-1) ^ m • y ∧
                                    ((F16.CoxeterSystem.geometricRepresentation cs) g)
                                        (FANLINK.lft χ n (F16.xv χ b)) =
                                      (-1) ^ n • y')
```

**4. The definitions, in words.** The Lean definition of the fan has a rule for pairs of vertices, `mixedAdj`. The printed definition uses linked pairs (Definition 1.1). This theorem shows that the two rules agree: if the difference of the times is from `-1` to `h + 1`, then `mixedAdj` holds if and only if one `g ∈ W` carries the two vectors `l_x`, `l_x'` to the two points. The factors `(-1)^m` belong to the lifts of a label.

The project definitions that the statement names:

- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights): `ω` is the family of the fundamental weights: `ω i` has the product 1 with the simple root `α_i` and the product 0 with the other simple roots, for the form with `⟨α_i, α_i⟩ = 1`.
- [`FANLINK.time`](VERIFY-DEFINITIONS.md#def-fanlink-time): The time of the lift number `m` of the label `a`: the level of `a` plus `m (h + 2)`.
- [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx): a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).
- [`FANLINK.lft`](VERIFY-DEFINITIONS.md#def-fanlink-lft): The lift number `m` of a vector `v`: `(-γ)^m v`, with the Coxeter element `γ` of the bipartite sequence.
- [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos): the positive roots `σ(u) α_i` (`u ∈ W`, `i ∈ B`) with every coefficient `≥ 0`, as a `Finset`: the image of the finite set `W × B`, filtered, union the image of `B`.
- [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation): The standard geometric representation of a Coxeter system: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F74.mixedAdj`](VERIFY-DEFINITIONS.md#def-f74-mixedadj): the vertex `v = (a, y)` of `X+` and the vertex `w = (b, y')` of `X-` are adjacent iff the pair of rays `(y, y')` is `W`-conjugate to `(ω_i, u ω_j)`, `u = t_e t_{-e} t_e ⋯` with `max(|dk| - 2, 0)` factors (`ℕ` subtraction), `e` the colour of `i` (`t_e = χ.prod e`).
- [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration): `k a` gives the angle `π k_a/(h+2)` of the ray of the almost positive root `a`. The conditions fix `k` at the start (`0` at `-α_i` for a node `i` of the first colour, `1` at `α_j` for a node `j` of the second colour) and say how `k` changes under the rotation `R` (`k + 2`) and under the reflection `S` (`-k`), with a half turn when the vector changes its sign. The values at other vectors are not used.
- [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv): a solution `x` of `x - c x = a`, chosen by `Classical.epsilon`.
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_B_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `a ∈ F16.aPos cs`, `b ∈ F16.aPos cs`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_B_c
#print FANLINK.UNIT_FANLINK
#print axioms ClusterFan.Theorem_B_c
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fanlink.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-10"></a>
### 1.10 Fan paper: Theorem B, part (3), the symmetries

**1. Informal statement.** The printed text is in entry 1.7. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Theorem_B_d`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_B_d : FANZETA.UNIT_FANZETA

def FANZETA.UNIT_FANZETA : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ((∀ (w : W),
                  (fun (K : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ FANZETA.wmul cs w '' K) '' FANZETA.cones cs χ ω k =
                    FANZETA.cones cs χ ω k) ∧
                (fun (K : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ FANZETA.zmul χ '' K) '' FANZETA.cones cs χ ω k =
                    FANZETA.cones cs χ ω k ∧
                  (fun (K : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ FANZETA.conj '' K) '' FANZETA.cones cs χ ω k =
                    FANZETA.cones cs χ ω k) ∧
              ∀ v ∈ F16.verts (F16.cpf cs χ),
                (∀ (w : W),
                    F16.act cs w v ∈ F16.verts (F16.cpf cs χ) ∧
                      ∀ (b : Bool),
                        FANZETA.wmul cs w (F74.xiRay χ k { half := b, vtx := v }) =
                          F74.xiRay χ k { half := b, vtx := F16.act cs w v }) ∧
                  (F16.Rx χ v ∈ F16.verts (F16.cpf cs χ) ∧
                      FANZETA.zmul χ (F74.xiRay χ k { half := false, vtx := v }) =
                          F74.xiRay χ k { half := true, vtx := v } ∧
                        FANZETA.zmul χ (F74.xiRay χ k { half := true, vtx := v }) =
                          F74.xiRay χ k { half := false, vtx := F16.Rx χ v }) ∧
                    F16.Sx χ v ∈ F16.verts (F16.cpf cs χ) ∧
                      F16.SRx χ v ∈ F16.verts (F16.cpf cs χ) ∧
                        FANZETA.conj (F74.xiRay χ k { half := false, vtx := v }) =
                            F74.xiRay χ k { half := false, vtx := F16.Sx χ v } ∧
                          FANZETA.conj (F74.xiRay χ k { half := true, vtx := v }) =
                            F74.xiRay χ k { half := true, vtx := F16.SRx χ v }
```

**4. The definitions, in words.** `cones cs χ ω k` is the set of the cones as sets of vectors. It is carried to itself by each `w ∈ W` (`wmul`), by the multiplication by `ζ` (`zmul`) and by the complex conjugation (`conj`). The second part gives the images of the rays: `ζ ρ_1(v) = ρ_2(v)`, `ζ ρ_2(v) = ρ_1(R v)`, and the conjugation acts on the first copy as `S` and on the second copy as the other reflection.

The project definitions that the statement names:

- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`FANZETA.wmul`](VERIFY-DEFINITIONS.md#def-fanzeta-wmul): An element `w` of the group on `V ⊕ iV`.
- [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray): `V ⊗ ℂ = V × V` (real part, imaginary part); the vertex `(half, (a, y))` goes to `exp(iθ) y = (cos θ • y, sin θ • y)`, `θ = xiAngle`.
- [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts): The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`.
- [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights): `ω` is the family of the fundamental weights: `ω i` has the product 1 with the simple root `α_i` and the product 0 with the other simple roots, for the form with `⟨α_i, α_i⟩ = 1`.
- [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx): 6.1: `S(f, wW_f) = (Sf, wW_f λ_f)`; on the vertex `(a, σ(u) x_a)`: `(S a, σ(u λ_{a}) x_{S a})`.
- [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx): a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).
- [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones): The set of the cones of the doubled cluster fan.
- [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx): a vertex `vtx` of `X = CPF(W)` in the copy `X+` (`half = false`, placed at `Φ(v) = ζ(a) y`) or `X-` (`half = true`, placed at `ν Φ(v)`, one half step on).
- [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx): `R(f, wW_f) = (Rf, wW_f κ_f)`; on the vertex `(a, σ(u) x_a)` (the face `f = {a}`, `u` chosen): `(R a, σ(u κ_{a}) x_{R a})`.
- [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx): JV (32): `SR(f, wW_f) = (SRf, wW_f μ_f)`, `μ_f = κ_f λ_{Rf}`.
- [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder): A linear order on the vertices of `CPF(W)`; the definition of homology needs an order.
- [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act): `u'.(a, y) = (a, σ(u') y)`.
- [`FANZETA.zmul`](VERIFY-DEFINITIONS.md#def-fanzeta-zmul): Multiplication by `ζ = exp(iπ/(h+2))` on `V ⊕ iV` (pairs of a real and an imaginary part).
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf): vertices `(a, y)` with `a ∈ Φ_{≥-1}` and `y ∈ W x_a`; faces `{(a, σ(u) x_a) : a ∈ f}` for `f ∈ Γ` and `u ∈ W` ("compatible root sets with ONE `u`"; `f = ∅` gives the empty face).
- [`FANZETA.conj`](VERIFY-DEFINITIONS.md#def-fanzeta-conj): Complex conjugation on `V ⊕ iV`.
- [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration): `k a` gives the angle `π k_a/(h+2)` of the ray of the almost positive root `a`. The conditions fix `k` at the start (`0` at `-α_i` for a node `i` of the first colour, `1` at `α_j` for a node `j` of the second colour) and say how `k` changes under the rotation `R` (`k + 2`) and under the reflection `S` (`-k`), with a half turn when the vector changes its sign. The values at other vectors are not used.
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_B_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_B_d
#print FANZETA.UNIT_FANZETA
#print axioms ClusterFan.Theorem_B_d
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fanzeta.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-11"></a>
### 1.11 Fan paper: Theorem C, reflections

**1. Informal statement** (the printed text of Theorem C of the fan paper).

> Let $w\in W$ and $d=\dim\ker(w^2-1)$. There is a complete simplicial fan in a real space of dimension $d$ whose set of rays is the disjoint union of two subsets $P_1$ and $P_2$, such that the subcomplex induced on $P_\nu$ is isomorphic to $\Orb_{S_\nu\circ w}(\CPF(W))$ for $\nu=1,2$. Hence
> \[
> \Ht_i\bigl(\Orb_{S_1\circ w}(\CPF(W));\Z\bigr)\cong\Ht^{d-2-i}\bigl(\Orb_{S_2\circ w}(\CPF(W));\Z\bigr)\qquad\text{for all }i.
> \]
> Both orbit complexes are pure and homotopy Cohen-Macaulay, and in particular Cohen-Macaulay over $\Z$. The link of each of their faces, the empty face included, is homotopy equivalent to a wedge of spheres of the dimension of the link. The sum of the dimensions of the two complexes is $d-2$.

**2. Lean theorem.** `ClusterFan.Theorem_C`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_C : FANJOIN.THMC

def FANJOIN.THMC : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (w : W) (d : ℕ),
      d = Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation cs) w ^ 2 - 1).ker →
        (∃ (ι : Type) (x : LinearOrder ι) (E : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (r : ι → (B →₀ ℝ) × (B →₀ ℝ)) (Φ :
            Finset (Finset ι)) (P₁ : Finset ι) (P₂ : Finset ι),
            Module.finrank ℝ ↥E = d ∧
              F74.IsCompleteFan E r Φ ∧
                Disjoint P₁ P₂ ∧
                  P₁ ∪ P₂ = F16.verts Φ ∧
                    F16.SimpIso (F1.induced Φ P₁) (F16.Kfw cs χ F16.Refl.S w) ∧
                      F16.SimpIso (F1.induced Φ P₂) (F16.Kfw cs χ F16.Refl.SR w)) ∧
          (∀ (i : ℤ),
              Nonempty
                (F1.homology (F16.Kfw cs χ F16.Refl.S w) i ≃ₗ[ℤ]
                  F1.cohomology (F16.Kfw cs χ F16.Refl.SR w) (↑d - 2 - i))) ∧
            (F1.IsPure (F16.Kfw cs χ F16.Refl.S w) ∧ F1.IsCM (F16.Kfw cs χ F16.Refl.S w)) ∧
              (F1.IsPure (F16.Kfw cs χ F16.Refl.SR w) ∧ F1.IsCM (F16.Kfw cs χ F16.Refl.SR w)) ∧
                F1.dim (F16.Kfw cs χ F16.Refl.S w) + F1.dim (F16.Kfw cs χ F16.Refl.SR w) = ↑d - 2
```

**4. The definitions, in words.** `Kfw cs χ Refl.S w` and `Kfw cs χ Refl.SR w` are the orbit complexes of `S_1 ∘ w` and of `S_2 ∘ w`. The clauses give the subspace `E` of dimension `d = dim ker(w² - 1)`, the complete simplicial fan `Φ` in it with the two sets of rays `P₁`, `P₂`, the two isomorphisms, the duality, the purity and the Cohen-Macaulay property of both complexes, and the sum `d - 2` of the dimensions.

The project definitions that the statement names:

- [`F1.cohomology`](VERIFY-DEFINITIONS.md#def-f1-cohomology): Reduced simplicial cohomology `H~^n(Δ; ℤ)`: the `n`-cocycles modulo the `n`-coboundaries.
- [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains): The chain group `C~_n(Δ; ℤ)`: integer coefficients on the `n`-faces (free with basis the faces).
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology): Reduced simplicial homology `H~_n(Δ; ℤ)`: the `n`-cycles modulo the `n`-boundaries (written as cycles modulo (boundaries ∩ cycles), which is the same for a complex).
- [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts): The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`.
- [`F16.SimpIso`](VERIFY-DEFINITIONS.md#def-f16-simpiso): `X ≅ Y`: there is a simplicial isomorphism from `X` to `Y` (the vertex types may differ).
- [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim): The dimension: one less than the largest number of vertices of a face; `dim {∅} = -1`.
- [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm): Cohen–Macaulay over `ℤ` (Reisner's condition with integer coefficients): `Δ` is a complex and for every face `s` of `Δ`, the empty face included, `H~_i(lk s; ℤ) = 0` for every `i < dim lk s`.
- [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan): every ray of a cone lies in `E`; the rays of a cone are linearly independent; two cones meet in the cone over their common generators; every point of `E` lies in a cone.
- [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx): a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).
- [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof): One vertex of an orbit complex: an orbit, given as the finite set `val` of its elements.
- [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains): The cochain group `C~^n(Δ; ℤ) = Hom_ℤ(C~_n(Δ; ℤ), ℤ)`.
- [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl)
- [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure): `Δ` is pure: every facet has dimension `dim Δ`.
- [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation): The standard geometric representation of a Coxeter system: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces): The faces of dimension `n` (with `n + 1` vertices).
- [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder): A linear order on the vertices of an orbit complex; the definition of homology needs an order.
- [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced): The induced (full) subcomplex `Δ[A] = {s ∈ Δ : s ⊆ A}`.
- [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw)
- [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd): The coboundary `C~^n → C~^m` (used with `m = n + 1`): the transpose `φ ↦ φ ∘ ∂` of the boundary `C~_m → C~_n`.
- [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd): The boundary map `C~_m(Δ; ℤ) → C~_n(Δ; ℤ)` (used with `m = n + 1`).

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_C' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `d = Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation cs) w ^ 2 - 1).ker`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_C
#print FANJOIN.THMC
#print axioms ClusterFan.Theorem_C
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fanjoin.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-12"></a>
### 1.12 Fan paper: Theorem C, the homotopy property

**1. Informal statement.** The printed text is in entry 1.11. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Reflections_homotopy`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Reflections_homotopy : REFLH.THMCH

def REFLH.THMCH : Prop :=
∀ (Q : F18.CoxFactor) (w : Q.G),
  ∃ (n₁ : ℕ) (n₂ : ℕ),
    REFLH.HCMW (F16.orbitC (F16.cpf Q.cs Q.chi) (F16.Tmap Q.chi F16.Refl.S w)) ↑n₁ ∧
      REFLH.HCMW (F16.orbitC (F16.cpf Q.cs Q.chi) (F16.Tmap Q.chi F16.Refl.SR w)) ↑n₂ ∧
        n₁ + n₂ = Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation Q.cs) w ^ 2 - 1).ker
```

**4. The definitions, in words.** `Tmap Q.chi Refl.S w` is `S_1 ∘ w` and `Tmap Q.chi Refl.SR w` is `S_2 ∘ w`. There are numbers `n₁` and `n₂` with the sum `dim ker(w² - 1)` such that the two orbit complexes have the property `HCMW` for them: pure of dimension `n_ν - 1`, Cohen-Macaulay over ℤ, homotopy Cohen-Macaulay, and all links are homotopy equivalent to wedges of spheres of the dimension of the link.

The project definitions that the statement names:

- [`REFLH.HCMW`](VERIFY-DEFINITIONS.md#def-reflh-hcmw): `K` is pure of dimension `n - 1`, Cohen-Macaulay over `ℤ` and homotopy Cohen-Macaulay; and for each face `A` of `K` the link of `A` has dimension `n - |A| - 1` and is homotopy equivalent to a wedge of `|χ~(lk A)|` spheres of this dimension.
- [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor): Fields: the index type `B` with its `Fintype` / `DecidableEq`, the Coxeter matrix `M`, the group `G` (`Group`, `Finite`), the Coxeter system `cs`, the bicolouring `chi`, and `IsIrreducible M`.
- [`F16.Tmap`](VERIFY-DEFINITIONS.md#def-f16-tmap): `g = F ∘ w`: `T(v) = F(w . v)`.
- [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx): a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).
- [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof): One vertex of an orbit complex: an orbit, given as the finite set `val` of its elements.
- [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl)
- [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder): A linear order on the vertices of `CPF(W)`; the definition of homology needs an order.
- [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation): The standard geometric representation of a Coxeter system: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.
- [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf): vertices `(a, y)` with `a ∈ Φ_{≥-1}` and `y ∈ W x_a`; faces `{(a, σ(u) x_a) : a ∈ f}` for `f ∈ Γ` and `u ∈ W` ("compatible root sets with ONE `u`"; `f = ∅` gives the empty face).
- [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc)
- [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder): A linear order on the vertices of an orbit complex; the definition of homology needs an order.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Reflections_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Reflections_homotopy
#print REFLH.THMCH
#print axioms ClusterFan.Reflections_homotopy
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Reflhcm.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-13"></a>
### 1.13 Fan paper: Theorem D, parts (1) to (4), homology

**1. Informal statement** (the printed text of Theorem D of the fan paper).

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

**2. Lean theorem.** `ClusterFan.Theorem_D_a`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_D_a : FANGAPB.THMD

def FANGAPB.THMD : Prop :=
∀ (Q : F18.CoxFactor) (H : Set (ℤ × Q.G)),
  ROTHOM.HOM (ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)) (Module.finrank ℂ ↥(FANGAPB.EH Q.chi H))
      Q.chi.order ∧
    (∀ (k : ℤ) (u : Q.G),
        FANGAPB.NrmZ Q H (k, u) →
          ROTHOM.TRACE (ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)) (FANGAPB.rowZ Q.chi (k, u))
            (Module.finrank ℂ ↥(FANGAPB.EH Q.chi H))
            (Module.finrank ℂ ↥(FANGAPB.EH Q.chi H ⊓ FANGAPB.Eig Q.chi (k, u))) Q.chi.order) ∧
      ∃ (p : ℤ × Q.G),
        ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H) = FANGAPB.KZ Q p ∧
          FANGAPB.EH Q.chi H = FANGAPB.Eig Q.chi p ∧
            ∀ τ ∈ F16.cpf Q.cs Q.chi,
              (∀ q ∈ H, Finset.image (FANGAPB.rowZ Q.chi q) τ = τ) ↔ Finset.image (FANGAPB.rowZ Q.chi p) τ = τ
```

**4. The definitions, in words.** `orbitS (cpf …) (Th Q.chi H)` is the complex `K`, `EH Q.chi H` is the space `E`, and `s` is its complex dimension. `HOM K s h`: `K` is pure and Cohen-Macaulay over ℤ of dimension `s - 1`, its reduced Euler characteristic is `-(-h-1)^s`, the homology in degree `s - 1` is free of rank `(h+1)^s`, and all other homology is zero. `NrmZ Q H (k, u)` is the printed condition on `g = R^k ∘ u` in part (3), and `TRACE` is the trace `(-1)^s (-h-1)^d` over ℤ and over ℚ. The last clause is part (4): one pair `p` has the same complex, the same space and the same invariant faces. The homotopy statements of (1) and (2) are in `Theorem_D_b`.

The project definitions that the statement names:

- [`ROTHOM.TRACE`](VERIFY-DEFINITIONS.md#def-rothom-trace): The claim (c) for an orbit complex `K` and a map `T`; a vertex `a` of `K` goes to its image `T(a)` (`imA T`).
- [`FANGAPB.Eig`](VERIFY-DEFINITIONS.md#def-fangapb-eig): `{ z ∈ V_ℂ : w z = exp(-2πi j/(h + 2)) z }`, for `p = (j, w)`.
- [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor): Fields: the index type `B` with its `Fintype` / `DecidableEq`, the Coxeter matrix `M`, the group `G` (`Group`, `Finite`), the Coxeter system `cs`, the bicolouring `chi`, and `IsIrreducible M`.
- [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc): the complex space `V_ℂ = ℂ ⊗ V`.
- [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx): a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).
- [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof): One vertex of an orbit complex: an orbit, given as the finite set `val` of its elements.
- [`FANGAPB.NrmZ`](VERIFY-DEFINITIONS.md#def-fangapb-nrmz): The condition on `g = R^k ∘ u` in part (3): for each `(j, w) ∈ H` there is `(j', w') ∈ H` with `(R^j ∘ w) ∘ g = g ∘ (R^(j') ∘ w')` on `CPF(W)`.
- [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder): A linear order on the vertices of `CPF(W)`; the definition of homology needs an order.
- [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf): vertices `(a, y)` with `a ∈ Φ_{≥-1}` and `y ∈ W x_a`; faces `{(a, σ(u) x_a) : a ∈ f}` for `f ∈ Γ` and `u ∈ W` ("compatible root sets with ONE `u`"; `f = ∅` gives the empty face).
- [`ROTHOM.HOM`](VERIFY-DEFINITIONS.md#def-rothom-hom): The claims (a) and (b) for a complex `K`, a number `s` and the Coxeter number `h`.
- [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz): The map `R^j ∘ w` on the vertices of `CPF(W)`, for `p = (j, w)` with `j ∈ ℤ`; `R` is the printed rotation (`Rx χ`).
- [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder): A linear order on the vertices of an orbit complex; the definition of homology needs an order.
- [`FANGAPB.EH`](VERIFY-DEFINITIONS.md#def-fangapb-eh): `E = { z ∈ V_ℂ : w z = exp(-2πi j/(h + 2)) z for all (j, w) ∈ H }`.
- [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits): The orbit complex of `Y` under `𝒯`: the vertices are the atoms, and a set of atoms is a face if and only if its union is a face of `Y`.
- [`FANGAPB.KZ`](VERIFY-DEFINITIONS.md#def-fangapb-kz): `Orb_T(CPF(W))` for `T = R^j ∘ w`, `p = (j, w)`.
- [`FANGAPB.Th`](VERIFY-DEFINITIONS.md#def-fangapb-th): The group `Θ_H` of the maps generated by the `R^j ∘ w`, `(j, w) ∈ H`: the maps of the elements of the subgroup of `ℤ × W` that `H` generates.
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_D_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_D_a
#print FANGAPB.THMD
#print axioms ClusterFan.Theorem_D_a
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fangapb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-14"></a>
### 1.14 Geometry paper: Theorem A, all groups and all levels, the maximal cones

**1. Informal statement** (the printed text of Theorem A of the geometry paper).

> Let $W$ be a finite irreducible reflection group of rank $n$, with either colouring of the diagram, and let $m\ge1$.
> \begin{enumerate}
> \item Let $n\le2$, or let $W$ be of type $A_3$, or let $m=1$ and let $W$ be of type $A_4$ or $B_3$. Then $\Fan_m$ is the fan of the faces of a convex polytope with $0$ in its interior, and it is the normal fan of a convex polytope.
> \item In all other cases every convex function on $\VC$ that is linear on each cone of $\Fan_m$ is linear. So $\Fan_m$ is neither the fan of the faces of a convex polytope nor the normal fan of a convex polytope.
> \end{enumerate}

**2. Lean theorem.** `ClusterFan.Classification`, in the file `ClusterFan/Separate.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Classification : FUSSCLASS.UNIT_FUSSCLASS

def FUSSCLASS.UNIT_FUSSCLASS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    Nonempty (F16.Bicolouring cs) ∧
      ∀ (χ : F16.Bicolouring cs) (m : ℕ),
        1 ≤ m →
          (∃! Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))), FANONE.IsFan cs χ m Φ) ∧
            ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
              FANONE.IsFan cs χ m Φ →
                (m = 1 →
                    ∀ (ω : B → B →₀ ℝ),
                      F74.IsFundamentalWeights M ω →
                        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                          F74.IsDecoration cs χ k →
                            Φ =
                              Finset.image (fun (c : Finset (F74.XiVtx B)) ↦ Finset.image FANONE.one c)
                                (F74.Xi cs χ ω k)) ∧
                  (2 ≤ m →
                      ∀ (Ψ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                        FUSSNP.IsClusterFan cs χ m Ψ ↔ Ψ = Φ) ∧
                    (FUSSCLASS.Listed M m → FUSSCLASS.Polytopal (FUSSNP.rays χ m) Φ) ∧
                      (¬FUSSCLASS.Listed M m → FUSSNP.NotPolytopal (FUSSNP.rays χ m) Φ)
```

**4. The definitions, in words.** `FANONE.IsFan cs χ m Φ` says that `Φ` is a complete simplicial fan on the ray vectors of the two copies of `CPF^(m)(W)`, and that a set of vertices of one copy spans a cone if and only if it is a face of `CPF^(m)(W)`. The theorem says that a two-colouring exists, and that for each one and each `m ≥ 1` there is exactly one such `Φ`. For `m = 1` it is the doubled cluster fan `Xi`, and for `m ≥ 2` it is the fan of the linked pairs (`IsClusterFan`). `Listed M m` is the list of part (1): `n ≤ 2`, or type `A_3`, or `m = 1` and type `A_4` or `B_3`, where a type means a numbering of the nodes that carries the Coxeter matrix to that of Mathlib. `Polytopal` has three clauses: there is a convex function that is linear on each cone and strictly convex on the fan; the fan is the fan of the faces of a convex polytope with `0` in its interior; and it is the normal fan of the convex hull of a finite set of linear functions. `NotPolytopal` says that each convex function that is linear on each cone is linear, that no such function is strictly convex on the fan, and that no set has the fan as the fan of its faces or as its normal fan. In this theorem "fan of the faces" and "normal fan" are said of the maximal cones only (`FUSSNP.IsFaceFan`, `FUSSNP.IsNormalFan`). `ClusterFan.Solution.Theorem_GeoA` (Section 1.0) says the same for all cones, as the paper prints it.

The project definitions that the statement names:

- [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder): A linear order on `Cop κ V` (any order would do); a local instance.
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`FUSSNP.NotPolytopal`](VERIFY-DEFINITIONS.md#def-fussnp-notpolytopal): The fan with the rays `r a` and the ray sets `Φ` is rigid and not polytopal: each convex function on the space that is linear on each cone of the fan is linear; no strictly convex function is linear on the cones; the fan is not the fan of the faces of a set `P`, and it is not the normal fan of a set `P` of linear functions.
- [`FUSSNP.IsClusterFan`](VERIFY-DEFINITIONS.md#def-fussnp-isclusterfan): `Φ` is the fan of level `m` that is made from the linked pairs of facets, given as the set of the ray sets of its cones. `vt` is a choice of coordinates for the vertices; `Φ` does not depend on it.
- [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights): `ω` is the family of the fundamental weights: `ω i` has the product 1 with the simple root `α_i` and the product 0 with the other simple roots, for the form with `⟨α_i, α_i⟩ = 1`.
- [`FANONE.IsFan`](VERIFY-DEFINITIONS.md#def-fanone-isfan): `Φ` is a complete simplicial fan on the ray vectors of the two copies of the vertices of `CPF^(m)(W)`, and a set of vertices of one copy spans a cone of `Φ` if and only if it is a face of `CPF^(m)(W)`. No symmetry of `Φ` is asked.
- [`FUSSCLASS.Polytopal`](VERIFY-DEFINITIONS.md#def-fussclass-polytopal): the fan with the rays `r a` and the ray sets `Φ` is polytopal: there is a function that is linear on each cone, convex, and strictly convex on the fan; the fan is the fan of the faces of a convex polytope `P` with `0` inside (`FANATYPEA.IsPolytope0`: `P` is the convex hull of a finite set, and each vector has a positive multiple in `P`); and it is the normal fan of the convex hull of a finite set of linear functions.
- [`FUSSNP.rays`](VERIFY-DEFINITIONS.md#def-fussnp-rays): The vector on the ray of a vertex: `a.cp` is the copy, `a.vx` is the vertex of `CPF^(m)(W)`, and the value is the printed vector `ρ_1` or `ρ_2` of this vertex, as a pair (real part, imaginary part).
- [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx): a vertex `vtx` of `X = CPF(W)` in the copy `X+` (`half = false`, placed at `Φ(v) = ζ(a) y`) or `X-` (`half = true`, placed at `ν Φ(v)`, one half step on).
- [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop): A vertex `vx` of `V` in the copy `cp`.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`FANONE.one`](VERIFY-DEFINITIONS.md#def-fanone-one): The vertex `(a, y)` of the copy `b` of `CPF(W)` as the vertex with the label `a` of colour 1 and the point `y` of the copy `b` of `CPF^(1)(W)`.
- [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration): `k a` gives the angle `π k_a/(h+2)` of the ray of the almost positive root `a`. The conditions fix `k` at the start (`0` at `-α_i` for a node `i` of the first colour, `1` at `α_j` for a node `j` of the second colour) and say how `k` changes under the rotation `R` (`k + 2`) and under the reflection `S` (`-k`), with a half turn when the vector changes its sign. The values at other vectors are not used.
- [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi): The simplicial complex of the doubled cluster fan `Fan(W)`: its facets are the unions of a facet of the first copy of `CPF(W)` and a facet of the second copy, such that each vertex of the one is joined to each vertex of the other (`mixedAdj`); its faces are all subsets of these facets.
- [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx): A vertex `(β, k, y)` of the Fuss complex: a coloured label `(β, k)` (`β` an almost positive root, `k` its colour) and a point `y`.
- [`FUSSCLASS.Listed`](VERIFY-DEFINITIONS.md#def-fussclass-listed): the list: the rank is at most two, or the type is `A_3`, or `m = 1` and the type is `A_4` or `B_3`.
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Classification' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Separate
#check @ClusterFan.Classification
#print FUSSCLASS.UNIT_FUSSCLASS
#print axioms ClusterFan.Classification
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fussclass.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-15"></a>
### 1.15 Geometry paper: Theorem A for m = 1, with the matrix

**1. Informal statement.** The printed text is in entry 1.14. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Proposition_9_20_b`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Proposition_9_20_b : FANEND.ANSWER

def FANEND.ANSWER : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ (N : Matrix B B ℝ),
              SEC9X.IsN χ ω N →
                ((∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))), FANATYPEA.IsPolytope0 P ∧ FANPOLY.IsFaceFanOf cs χ ω k P) ↔
                    FANEND.SmallType M) ∧
                  ((∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                        FANPOLY.LinearOnCones cs χ ω k f ∧ FANPOLY.StrictlyConvex cs χ ω k f) ↔
                      FANEND.SmallType M) ∧
                    ((∃ (S : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)),
                          S.Finite ∧ FANPOLY.IsNormalFanOf cs χ ω k ((convexHull ℝ) S)) ↔
                        FANEND.SmallType M) ∧
                      (spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2 ↔ FANEND.SmallType M)
```

**4. The definitions, in words.** `N` is the matrix of the paper for `m = 1` (`IsN χ ω N`). `SmallType M` is the list for `m = 1`: `n ≤ 2`, or a numbering of the nodes carries the Coxeter matrix to that of `A_3`, `A_4` or `B_3` in Mathlib. The theorem says that each of the following is equivalent to `SmallType M`: the fan is the fan of the faces of a convex polytope with `0` in its interior; there is a strictly convex function that is linear on each cone; the fan is the normal fan of the convex hull of a finite set of linear functions; and the spectral radius of `N` is less than 2. The spectral test is not a part of the printed Theorem A; it is Theorem 6.1 of the paper.

The project definitions that the statement names:

- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`FANATYPEA.IsPolytope0`](VERIFY-DEFINITIONS.md#def-fanatypea-ispolytope0): `P` is a convex polytope with `0` in its interior: `P` is the convex hull of a finite set, and each vector has a positive multiple in `P`.
- [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones): `f` is linear on each cone of the doubled cluster fan.
- [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights): `ω` is the family of the fundamental weights: `ω i` has the product 1 with the simple root `α_i` and the product 0 with the other simple roots, for the form with `⟨α_i, α_i⟩ = 1`.
- [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof): The set `P` of linear functions has the fan as its normal fan: each maximal cone is the set of the vectors `z` at which some `p` in `P` has the largest value of all elements of `P`.
- [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex): `f` is strictly convex on the fan: `f (z + z') ≤ f z + f z'`, with equality only if `z` and `z'` lie in a common cone of the fan.
- [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof): `P` has the cones of the fan as the cones over its faces: for each maximal cone there is a linear function `L` with `L ≤ 1` on `P` such that the cone consists of the nonnegative multiples of the points `p` of `P` with `L p = 1`.
- [`SEC9X.IsN`](VERIFY-DEFINITIONS.md#def-sec9x-isn): `N` is the matrix `(N_ij)` of Section 9.4: `N_ij = p_ij + Σ r_x`, with `p_ij = 0` for `j ∉ I_t` and the sum over the places `x = (t_x, j)` in `X_i`; for each node `i` and each `t` with `i ∈ I_(t-1)`.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration): `k a` gives the angle `π k_a/(h+2)` of the ray of the almost positive root `a`. The conditions fix `k` at the start (`0` at `-α_i` for a node `i` of the first colour, `1` at `α_j` for a node `j` of the second colour) and say how `k` changes under the rotation `R` (`k + 2`) and under the reflection `S` (`-k`), with a half turn when the vector changes its sign. The values at other vectors are not used.
- [`FANEND.SmallType`](VERIFY-DEFINITIONS.md#def-fanend-smalltype): `n ≤ 2`, or `W` is of type `A_3`, `A_4` or `B_3`: a numbering of the nodes carries `M` to the Coxeter matrix `A 3`, `A 4` or `B 3` of Mathlib.
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Proposition_9_20_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `SEC9X.IsN χ ω N`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Proposition_9_20_b
#print FANEND.ANSWER
#print axioms ClusterFan.Proposition_9_20_b
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fanend.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-16"></a>
### 1.16 Geometry paper: Theorem A (2) for m ≥ 2, the cones as sets

**1. Informal statement.** The printed text is in entry 1.14. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Theorem_11_35_a`, in the file `ClusterFan/Separate.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_11_35_a : FCJOINF.NOPOLY

def FCJOINF.NOPOLY : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    3 ≤ Fintype.card B →
      ∀ (χ : F16.Bicolouring cs),
        4 < χ.order →
          ∀ (m : ℕ),
            2 ≤ m →
              (∃! st : B → B, FUSSLEM.IsStar χ st) ∧
                ∀ (st : B → B),
                  FUSSLEM.IsStar χ st →
                    FCJOINF.IsFanS cs χ m (VIII11M.Fanm χ st m) ∧
                      (∀ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                          ConvexOn ℝ Set.univ f →
                            FCJOINF.LinC (VIII11M.Fanm χ st m) f →
                              ∃ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ), ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), f z = L z) ∧
                        (¬∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                              FCJOINF.LinC (VIII11M.Fanm χ st m) f ∧ FCJOINF.StrC (VIII11M.Fanm χ st m) f) ∧
                          (¬∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))), FCJOINF.FaceC (VIII11M.Fanm χ st m) P) ∧
                            ¬∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)), FCJOINF.NormC (VIII11M.Fanm χ st m) P
```

**4. The definitions, in words.** `n ≥ 3`, `h > 4`, `m ≥ 2`. `Fanm χ st m` is the fan `Ξ_m` as a set of cones; `st` is the map `i ↦ i*` of the nodes, which exists and is unique. `IsFanS` says that this set of cones is a complete simplicial fan with the printed rays. The next clause is the first sentence of part (2): a convex function that is linear on each cone is linear. The last three clauses say that no strictly convex function is linear on the cones, that no set `P` has the fan as the fan of its faces, and that no set of linear functions has it as its normal fan. The sets `P` are arbitrary, so this is stronger than the statement for polytopes.

The project definitions that the statement names:

- [`FUSSLEM.IsStar`](VERIFY-DEFINITIONS.md#def-fusslem-isstar): `i ↦ i*`: the map of the nodes with `F_h α_i = -α_(i*)`.
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`FCJOINF.LinC`](VERIFY-DEFINITIONS.md#def-fcjoinf-linc): `f` is linear on each cone of the fan `𝒞`.
- [`FCJOINF.IsFanS`](VERIFY-DEFINITIONS.md#def-fcjoinf-isfans): `Σ` is a complete simplicial fan in `V ⊗ ℂ`, its rays are the rays of the vectors `ρ_1(v)` and `ρ_2(v)`, `v` a vertex of `CPF^(m)(W)`, and for each copy the vectors `ρ_ν(v)`, `v ∈ A`, span a cone of `Σ` if and only if `A` is a face: the cones of `Σ` are the cones over the sets of an index set `Φ` with these properties.
- [`FCJOINF.NormC`](VERIFY-DEFINITIONS.md#def-fcjoinf-normc): `𝒞` is the normal fan of the set `P` of linear functions: each maximal cone is the set of the vectors at which one `p ∈ P` has the largest value of all elements of `P`.
- [`FCJOINF.FaceC`](VERIFY-DEFINITIONS.md#def-fcjoinf-facec): `𝒞` is the fan of the faces of `P`: each maximal cone is the cone over the face `{p ∈ P : L(p) = 1}` for a linear function `L` with `L ≤ 1` on `P`.
- [`VIII11M.Fanm`](VERIFY-DEFINITIONS.md#def-viii11m-fanm): The fan `Fan_m`: all cones `τ(A, A')` of the linked pairs of facets, and all their faces.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`FCJOINF.StrC`](VERIFY-DEFINITIONS.md#def-fcjoinf-strc): `f` is strictly convex on the fan `𝒞`: `f(z + z') ≤ f(z) + f(z')`, with equality only if `z` and `z'` are in one cone of `𝒞`.
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_11_35_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `4 < χ.order`, `2 ≤ m`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Separate
#check @ClusterFan.Theorem_11_35_a
#print FCJOINF.NOPOLY
#print axioms ClusterFan.Theorem_11_35_a
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fcjoinf.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-17"></a>
### 1.17 Geometry paper: Theorem A (2) for m ≥ 2, with the matrix

**1. Informal statement.** The printed text is in entry 1.14. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Theorem_11_35_b`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_11_35_b : FUSSNP.UNIT_FUSSNP

def FUSSNP.UNIT_FUSSNP : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (ω : B → B →₀ ℝ),
          F74.IsFundamentalWeights M ω →
            ∀ (μ φ : ℝ),
              0 < φ →
                2 * φ ≤ μ →
                  ↑χ.order * μ + 2 * φ = Real.pi →
                    (∃! N : Matrix B B ℝ, FUSSNP.IsAngleMatrix cs χ μ φ ω N) ∧
                      (3 ≤ Fintype.card B →
                        4 < χ.order →
                          ∀ (N : Matrix B B ℝ),
                            FUSSNP.IsAngleMatrix cs χ μ φ ω N → 2 < spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)))) ∧
        ∀ (m : ℕ),
          2 ≤ m →
            (∃! Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))), FUSSNP.IsClusterFan cs χ m Φ) ∧
              ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                FUSSNP.IsClusterFan cs χ m Φ →
                  (FUSSRED.IsFussFan cs χ m Φ ∧ FUSSRED.ConjInv χ m Φ ∧ ∀ c ∈ Φ, Finset.image (FUSSA1.zt χ m) c ∈ Φ) ∧
                    (∀ (ω : B → B →₀ ℝ) (N : Matrix B B ℝ),
                        F74.IsFundamentalWeights M ω →
                          FUSSNP.IsAngleMatrix cs χ (↑m * Real.pi / (↑m * ↑χ.order + 2))
                              (Real.pi / (↑m * ↑χ.order + 2)) ω N →
                            2 < spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) →
                              FUSSNP.NotPolytopal (FUSSNP.rays χ m) Φ) ∧
                      (3 ≤ Fintype.card B → 4 < χ.order → FUSSNP.NotPolytopal (FUSSNP.rays χ m) Φ)
```

**4. The definitions, in words.** The same conclusion (`NotPolytopal`) for the fan as a family of sets of rays, and the reason: the matrix `N(μ, φ)` of the text exists and is unique, and for `n ≥ 3` and `h > 4` its spectral radius is greater than 2. For `m ≥ 2` the angles are `μ = mπ/(mh+2)` and `φ = π/(mh+2)`.

The project definitions that the statement names:

- [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder): A linear order on `Cop κ V` (any order would do); a local instance.
- [`FUSSRED.IsFussFan`](VERIFY-DEFINITIONS.md#def-fussred-isfussfan)
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`FUSSNP.IsAngleMatrix`](VERIFY-DEFINITIONS.md#def-fussnp-isanglematrix): `N` is the matrix `N(μ, φ)`:
- [`FUSSNP.NotPolytopal`](VERIFY-DEFINITIONS.md#def-fussnp-notpolytopal): The fan with the rays `r a` and the ray sets `Φ` is rigid and not polytopal: each convex function on the space that is linear on each cone of the fan is linear; no strictly convex function is linear on the cones; the fan is not the fan of the faces of a set `P`, and it is not the normal fan of a set `P` of linear functions.
- [`FUSSA1.zt`](VERIFY-DEFINITIONS.md#def-fussa1-zt): The vertex map of multiplication by `ζ = exp(πi/L)`, `L = mh + 2`: `(1, v) ↦ (2, v)` and `(2, v) ↦ (1, R^(L-1) v)`.
- [`FUSSNP.IsClusterFan`](VERIFY-DEFINITIONS.md#def-fussnp-isclusterfan): `Φ` is the fan of level `m` that is made from the linked pairs of facets, given as the set of the ray sets of its cones. `vt` is a choice of coordinates for the vertices; `Φ` does not depend on it.
- [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights): `ω` is the family of the fundamental weights: `ω i` has the product 1 with the simple root `α_i` and the product 0 with the other simple roots, for the form with `⟨α_i, α_i⟩ = 1`.
- [`FUSSNP.rays`](VERIFY-DEFINITIONS.md#def-fussnp-rays): The vector on the ray of a vertex: `a.cp` is the copy, `a.vx` is the vertex of `CPF^(m)(W)`, and the value is the printed vector `ρ_1` or `ρ_2` of this vertex, as a pair (real part, imaginary part).
- [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop): A vertex `vx` of `V` in the copy `cp`.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx): A vertex `(β, k, y)` of the Fuss complex: a coloured label `(β, k)` (`β` an almost positive root, `k` its colour) and a point `y`.
- [`FUSSRED.ConjInv`](VERIFY-DEFINITIONS.md#def-fussred-conjinv): `Φ` is invariant under complex conjugation: the vertex map `S₁` on the first copy and `S₂` on the second copy maps faces to faces.
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_11_35_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_11_35_b
#print FUSSNP.UNIT_FUSSNP
#print axioms ClusterFan.Theorem_11_35_b
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fussnp.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-18"></a>
### 1.18 Geometry paper: Theorem A, the forms of the fan agree

**1. Informal statement.** The printed text is in entry 1.14. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Theorem_11_35_c`, in the file `ClusterFan/Separate.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_11_35_c : FANGAPC.FANS

def FANGAPC.FANS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        (∀ (b : Bool), ∀ v ∈ F16.verts (P1OF.cpfL cs χ m), FUSSRAY.ray χ m b v = VIII11J.rp χ m b v) ∧
          (Fintype.card B ≤ 2 →
              ∃ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                FANGAPC.P12 cs χ m Φ ∧ FANGAPC.P3 cs χ m Φ ∧ FANGAPC.P4 χ m Φ) ∧
            (2 ≤ m →
                ∃ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                  FANGAPC.P12 cs χ m Φ ∧ FANGAPC.P3 cs χ m Φ) ∧
              ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                FANGAPC.P12 cs χ m Φ →
                  (2 ≤ m → ∀ (st : B → B), FUSSLEM.IsStar χ st → FANGAPC.conesOf χ m Φ = VIII11M.Fanm χ st m) ∧
                    (m = 1 →
                      (∃ (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                          F74.IsFundamentalWeights M ω ∧ F74.IsDecoration cs χ k) ∧
                        ∀ (ω : B → B →₀ ℝ),
                          F74.IsFundamentalWeights M ω →
                            ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                              F74.IsDecoration cs χ k → FANGAPC.conesOf χ m Φ = FANZETA.cones cs χ ω k)
```

**4. The definitions, in words.** The Lean files have more than one form of the fan. This theorem shows that they are the same: a complete simplicial fan with the printed rays and the property (2) of the fan (`P12`) has the set of cones `Fanm` for `m ≥ 2`, and the set of cones of the doubled cluster fan for `m = 1`. It also gives the numbers of the maximal cones in rank 1 and 2.

The project definitions that the statement names:

- [`FUSSLEM.IsStar`](VERIFY-DEFINITIONS.md#def-fusslem-isstar): `i ↦ i*`: the map of the nodes with `F_h α_i = -α_(i*)`.
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`FANGAPC.P3`](VERIFY-DEFINITIONS.md#def-fangapc-p3): The property (3) of Theorem 9.4: `W`, the multiplication by `ζ = exp(πi/(mh + 2))` and the complex conjugation map cones of `Φ` to cones of `Φ`.
- [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts): The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`.
- [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl): `CPF^(m)(W)` as in Section 5.1: the faces `[f, z]`, `f` a face of the `m`-cluster complex `gammaP`, `z ∈ W`.
- [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights): `ω` is the family of the fundamental weights: `ω i` has the product 1 with the simple root `α_i` and the product 0 with the other simple roots, for the form with `⟨α_i, α_i⟩ = 1`.
- [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones): The set of the cones of the doubled cluster fan.
- [`FANGAPC.P12`](VERIFY-DEFINITIONS.md#def-fangapc-p12): A cone is given by the set of its rays; the index `⟨ν, v⟩` stands for the vector `ρ_1(v)` (`ν = false`) or `ρ_2(v)` (`ν = true`).
- [`FANGAPC.conesOf`](VERIFY-DEFINITIONS.md#def-fangapc-conesof): The set of the cones of `Φ`, as sets of points of `V_ℂ`.
- [`VIII11J.rp`](VERIFY-DEFINITIONS.md#def-viii11j-rp): The printed vectors (formula (2.5) of both papers) of a vertex `v = (a, y)` of `CPF^(m)(W)`: `ρ_1(v) = ε(a) ζ^(m p(a)) y` (`b = false`) and `ρ_2(v) = ζ ρ_1(v)` (`b = true`), `ζ = exp(πi/(mh + 2))`.
- [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder): A linear order on the vertices;.
- [`VIII11M.Fanm`](VERIFY-DEFINITIONS.md#def-viii11m-fanm): The fan `Fan_m`: all cones `τ(A, A')` of the linked pairs of facets, and all their faces.
- [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop): A vertex `vx` of `V` in the copy `cp`.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration): `k a` gives the angle `π k_a/(h+2)` of the ray of the almost positive root `a`. The conditions fix `k` at the start (`0` at `-α_i` for a node `i` of the first colour, `1` at `α_j` for a node `j` of the second colour) and say how `k` changes under the rotation `R` (`k + 2`) and under the reflection `S` (`-k`), with a half turn when the vector changes its sign. The values at other vectors are not used.
- [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx): A vertex `(β, k, y)` of the Fuss complex: a coloured label `(β, k)` (`β` an almost positive root, `k` its colour) and a point `y`.
- [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray): The rays of the two copies, in `V ⊗ ℂ = V × V` (real part, imaginary part): with `ζ = exp(πi/(mh + 2))` and the phase number `n` of `v = (a, p)`, the vector `ρ₁(v) = ζ^n p` (`b = false`) and `ρ₂(v) = ζ^(n+1) p` (`b = true`).
- [`FANGAPC.P4`](VERIFY-DEFINITIONS.md#def-fangapc-p4): The property (4) of Theorem 9.4: the number of the maximal cones.
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_11_35_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Separate
#check @ClusterFan.Theorem_11_35_c
#print FANGAPC.FANS
#print axioms ClusterFan.Theorem_11_35_c
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fangapc.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-19"></a>
### 1.19 Geometry paper: Theorem B

**1. Informal statement** (the printed text of Theorem B of the geometry paper).

> Let $W$ be a finite irreducible reflection group. Each point of $\VC$ lies in a cone of $\Fan(W)$ that belongs to two clusters and an element of $W$. If we forget the element of $W$ and keep the coordinates in the cone, we get a homeomorphism from $\VC^{\mathrm{reg}}/W$ onto the cluster stability space of $W$.

**2. Lean theorem.** `ClusterFan.Theorem_10_5`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_10_5 : JOIN68.VIII_10_5

def JOIN68.VIII_10_5 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∃ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))), F74.IsDecoration cs χ k) ∧
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            (∃! P : CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ), JOIN68.IsPi cs χ k P) ∧
              ∀ (P : CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)),
                JOIN68.IsPi cs χ k P →
                  (Continuous P ∧
                      IsProperMap P ∧
                        Function.Surjective P ∧ ∀ (u v : CLCHART.VC cs), P u = P v ↔ ∃ (g : W), g • v = u) ∧
                    ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀),
                      (∀ (i j : B), A.v s₀ (e i) (e j) = CLCHART.v0 χ i j) →
                        (∃! T : ↑(VIII10A.TT χ) ≃ₜ A.X, JOIN68.IsTheta cs χ A s₀ e T) ∧
                          ∀ (T : ↑(VIII10A.TT χ) ≃ₜ A.X),
                            JOIN68.IsTheta cs χ A s₀ e T →
                              (∃ (Ψ : MulAction.orbitRel.Quotient W (CLCHART.VC cs) ≃ₜ A.X × A.X),
                                  (∀ (u : CLCHART.VC cs), Ψ ⟦u⟧ = (T (P u).1, T (P u).2)) ∧
                                    ⇑Ψ '' Quotient.mk (MulAction.orbitRel W (CLCHART.VC cs)) '' CLCHART.Reg cs =
                                      A.S) ∧
                                Nonempty (MulAction.orbitRel.Quotient W ↑(CLCHART.Reg cs) ≃ₜ ↑A.S) ∧
                                  IsOpen A.S ∧
                                    IsPathConnected A.S ∧
                                      (∀ u ∈ CLCHART.Reg cs, ∀ (w : W), w • u = u → w = 1) ∧
                                        ∃ (h :
                                          Set.MapsTo (fun (u : CLCHART.VC cs) ↦ (T (P u).1, T (P u).2))
                                            (CLCHART.Reg cs) A.S),
                                          IsQuotientCoveringMap
                                              (Set.MapsTo.restrict (fun (u : CLCHART.VC cs) ↦ (T (P u).1, T (P u).2))
                                                (CLCHART.Reg cs) A.S h)
                                              W ∧
                                            IsCoveringMap
                                              (Set.MapsTo.restrict (fun (u : CLCHART.VC cs) ↦ (T (P u).1, T (P u).2))
                                                (CLCHART.Reg cs) A.S h)
```

**4. The definitions, in words.** `IsPi` says that `P` is the map of the text: it forgets the element of `W` and keeps the coordinates in the cone. The map exists and is unique. It is continuous, proper and surjective, and two points have the same image if and only if they are in one orbit of `W`. `A : TropAtlas` is an exchange graph with its tropical coordinates, the condition on `A.v s₀` says that it belongs to `W`, and `A.S` is its cluster stability space. The later clauses give the homeomorphism from `V_ℂ/W` onto `X × X` that carries `V_ℂ^reg/W` onto `A.S`, and they say that `A.S` is open and path connected, that `W` acts freely on `V_ℂ^reg`, and that `V_ℂ^reg → A.S` is a covering map with the group `W`.

The project definitions that the statement names:

- [`JOIN68.IsTheta`](VERIFY-DEFINITIONS.md#def-join68-istheta): `ϑ`: the homeomorphism with `φ(κ₀) ∘ ϑ = q_O`, for the cluster `O` of the negative simple roots.
- [`CLCHART.v0`](VERIFY-DEFINITIONS.md#def-clchart-v0): The bipartite matrix of the colouring: `2 cos(π/m_ij)` from white (`false`) to black (`true`), the negative from black to white.
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex): the topology of the tropical cluster space: a point is the family of its coordinates in all charts, with the topology of the product.
- [`JOIN68.IsPi`](VERIFY-DEFINITIONS.md#def-join68-ispi): `Π`: the point of the maximal cone `τ(C, D, g)` with the coefficients `y` on the vertices of the first copy (over the cluster `C`, list `a`) and `x` on those of the second copy (over the cluster `D`, list `b`) goes to `(φ, ψ)`, `φ` = the coefficients of the second copy, `ψ` = those of the first copy.
- [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x): The tropical cluster space: the copies of `ℝ^{I(s)}` glued by the transition maps; a point is the family of its coordinates in all charts.
- [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg): The complement of the complexified reflecting hyperplanes: no reflection of `W` fixes the point.
- [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas): The tropical data of an exchange graph (Bridgeland-Ruddat, Definition 2.1 and Section 3.3): vertices `V`, the edges `I s` at the vertex `s`, exchange matrices `v`, end points `tgt`, edge bijections `ρ`, and the transition maps `φ s t = φ_{ℝ^t}(s, t)` with the cocycle rule; mutation rules on each edge; the graph is connected.
- [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s): The cluster stability space (Bridgeland-Ruddat, Definition 8.1): the points `(x, y)` of `X × X` such that at some vertex `a` all coordinates of `φ(a)(x) + i φ(a)(y)` lie in the semi-closed half-plane.
- [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt): The set `𝒯` of the functions `φ ≥ 0` on the set of labels whose support consists of pairwise compatible labels.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration): `k a` gives the angle `π k_a/(h+2)` of the ray of the almost positive root `a`. The conditions fix `k` at the start (`0` at `-α_i` for a node `i` of the first colour, `1` at `α_j` for a node `j` of the second colour) and say how `k` changes under the rotation `R` (`k + 2`) and under the reflection `S` (`-k`), with a half turn when the vector changes its sign. The values at other vectors are not used.
- [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc): `V_ℂ = V + iV`, a pair `(real part, imaginary part)` in the coordinates of the simple roots, with the product topology.
- [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl): The labels.
- [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc)
- [`CLCHART.instMulActionVC`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionvc): `W` acts on `V_ℂ` by the reflection representation on both parts.
- [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg)
- [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_10_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_10_5
#print JOIN68.VIII_10_5
#print axioms ClusterFan.Theorem_10_5
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Join68.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-20"></a>
### 1.20 Geometry paper: Theorem C

**1. Informal statement** (the printed text of Theorem C of the geometry paper).

> For every finite irreducible reflection group $W$, the cluster stability space of $W$ and $\VC^{\mathrm{reg}}/W$ are isomorphic as complex manifolds.

**2. Lean theorem.** `ClusterFan.Theorem_10_9_a`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_10_9_a : HOLALL.UNIT_HOLALL

def HOLALL.UNIT_HOLALL : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs),
  CLFOLDOPP.HolForm cs χ ∧
    (∃ (Ψ :
        Diffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) (CLFOLDOPP.Orb cs)
          ↑(CLHALF.CS χ) ⊤),
        CLMFD.SolCoord cs χ ⇑Ψ ∧
          ((IsLocalDiffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) ⊤
                fun (e : ↑(CLCHART.Reg cs)) ↦ Ψ (CLFOLDOPP.oc cs e)) ∧
              IsQuotientCoveringMap (fun (e : ↑(CLCHART.Reg cs)) ↦ Ψ (CLFOLDOPP.oc cs e)) W) ∧
            (∀ (x : CLFOLDOPP.Orb cs),
                Function.Bijective ⇑(FundamentalGroup.map { toFun := ⇑Ψ, continuous_toFun := ⋯ } x)) ∧
              ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (o : B ≃ A.I s₀),
                (∀ (i j : B), A.v s₀ (o i) (o j) = CLCHART.v0 χ i j) →
                  ∃ (T : ↑(VIII10A.TT χ) ≃ₜ A.X),
                    JOIN68.IsTheta cs χ A s₀ o T ∧
                      ∃ (Ω : CLFOLDOPP.Orb cs ≃ₜ ↑A.S),
                        ∀ (x : CLFOLDOPP.Orb cs), ↑(Ω x) = (T (↑(Ψ x)).1, T (↑(Ψ x)).2)) ∧
      REDUCE.TubeStar cs χ
```

**4. The definitions, in words.** `Orb cs` is the complex manifold `V_ℂ^reg/W`, and `CS χ` is the cluster stability space in the model of clusters. `Diffeomorph … ⊤` over ℂ is a biholomorphic map. The theorem gives a biholomorphic map `Ψ` from `V_ℂ^reg/W` onto `CS χ`. Its chart coordinates are solutions of the printed system of differential equations (`SolCoord`), the map from `V_ℂ^reg` is locally biholomorphic and a covering with the group `W`, and `Ψ` induces isomorphisms of the fundamental groups. The last clause identifies `CS χ` with the space `A.S` of each exchange graph that belongs to `W`. `HolForm` and `TubeStar` are intermediate statements of the proof.

The project definitions that the statement names:

- [`JOIN68.IsTheta`](VERIFY-DEFINITIONS.md#def-join68-istheta): `ϑ`: the homeomorphism with `φ(κ₀) ∘ ϑ = q_O`, for the cluster `O` of the negative simple roots.
- [`CLCHART.v0`](VERIFY-DEFINITIONS.md#def-clchart-v0): The bipartite matrix of the colouring: `2 cos(π/m_ij)` from white (`false`) to black (`true`), the negative from black to white.
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc): The orbit of a regular point.
- [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex): the topology of the tropical cluster space: a point is the family of its coordinates in all charts, with the topology of the product.
- [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x): The tropical cluster space: the copies of `ℝ^{I(s)}` glued by the transition maps; a point is the family of its coordinates in all charts.
- [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg): The complement of the complexified reflecting hyperplanes: no reflection of `W` fixes the point.
- [`CLMFD.sCharted`](VERIFY-DEFINITIONS.md#def-clmfd-scharted): the complex structure of `S`: the atlas is the set of the flat charts `(U_α, w_α)`.
- [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs): The cluster stability space `S` in the space `X × X`: some cluster has all its coordinates `q_c(x)_i + i q_c(y)_i` in the half-plane `{z ≠ 0, 0 ≤ arg z < π}`.
- [`CLMFD.instChartedSpaceForallComplexElemVCReg`](VERIFY-DEFINITIONS.md#def-clmfd-instchartedspaceforallcomplexelemvcreg): the complex structure of `V_ℂ^reg`: one chart, the coordinates `vc` of a vector of `V_ℂ` in the basis of the simple roots.
- [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas): The tropical data of an exchange graph (Bridgeland-Ruddat, Definition 2.1 and Section 3.3): vertices `V`, the edges `I s` at the vertex `s`, exchange matrices `v`, end points `tgt`, edge bijections `ρ`, and the transition maps `φ s t = φ_{ℝ^t}(s, t)` with the cocycle rule; mutation rules on each edge; the graph is connected.
- [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s): The cluster stability space (Bridgeland-Ruddat, Definition 8.1): the points `(x, y)` of `X × X` such that at some vertex `a` all coordinates of `φ(a)(x) + i φ(a)(y)` lie in the semi-closed half-plane.
- [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt): The set `𝒯` of the functions `φ ≥ 0` on the set of labels whose support consists of pairwise compatible labels.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb): The orbit space `V_ℂ^reg / W`.
- [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc): `V_ℂ = V + iV`, a pair `(real part, imaginary part)` in the coordinates of the simple roots, with the product topology.
- [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl): The labels.
- [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc)
- [`REDUCE.TubeStar`](VERIFY-DEFINITIONS.md#def-reduce-tubestar)
- [`CLFOLDOPP.HolForm`](VERIFY-DEFINITIONS.md#def-clfoldopp-holform): `(I)_W`: some biholomorphic map `Φ : V_ℂ^reg / W → S` has the functions of `Sol(W)` as the pullbacks of the flat functions.
- [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg)
- [`CLMFD.SolCoord`](VERIFY-DEFINITIONS.md#def-clmfd-solcoord): the chart coordinates of the map `Ψ : V_ℂ^reg / W → S` are period functions: near each regular point `e`, for each flat chart `w_α` at `Ψ[e]`, each coordinate of `w_α(Ψ[z])` is an element of `Sol(W)` near `e`.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_10_9_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_10_9_a
#print HOLALL.UNIT_HOLALL
#print axioms ClusterFan.Theorem_10_9_a
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Holall.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-21"></a>
### 1.21 Geometry paper: Theorem C, the parts of Theorem 8.7

**1. Informal statement.** The printed text is in entry 1.20. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Theorem_10_9_b`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_10_9_b : FLISO3.UNIT_FLISO3

def FLISO3.UNIT_FLISO3 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs),
  FLISO3.S_dict cs χ ∧
    FLISO3.S_charts cs χ ∧
      FLISO3.S_BR cs hM χ ∧
        FLISO3.S_hol cs hM χ ∧
          FLISO3.S_gen cs ∧
            FLISO3.S_rows cs χ ∧
              FLISO3.S_flat cs χ ∧
                FLISO3.S_glue cs χ ∧
                  FLISO3.S_loop cs χ ∧ FLISO3.S_sheet cs χ ∧ FLISO3.S_BRstep cs χ ∧ FLISO3.S_orbit cs
```

**4. The definitions, in words.** A conjunction of twelve named statements. `S_hol` is Theorem 8.7 of the paper: the complex manifold, the biholomorphic map, the germs of the solutions, and the map to the space of each exchange graph. The other ones are statements on the charts, on the solutions of the system and on the gluing, which the proof uses. `S_BR` compares the charts of the paper with those of Bridgeland and Ruddat; it is proved, and it does not assume their Theorem 9.4.

The project definitions that the statement names:

- [`FLISO3.S_dict`](VERIFY-DEFINITIONS.md#def-fliso3-s-dict): (a) `z_C = q̄_C(ψ) + i q_C(φ) = i conj w_C`; (b) `Gm c' c` is the matrix `G^{C'C}`; (c) the numbers `exB c x e = B^C_xe` are those of formula (10.3); (d) a frame is a family of germs of solutions of formula (10.14) that is a basis of the space of these germs; (e) `q̄_C` is the map `q_C` of the other colouring, and the numbers `K` are the numbers `G` of the other colouring.
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`FLISO3.S_rows`](VERIFY-DEFINITIONS.md#def-fliso3-s-rows): Lemma VI.40; the entry `B^C_xx` is `0` in the print, so `e ≠ x`.
- [`FLISO3.S_BR`](VERIFY-DEFINITIONS.md#def-fliso3-s-br): Proposition 10.10, for each exchange graph `A` that belongs to `W`.
- [`FLISO3.S_orbit`](VERIFY-DEFINITIONS.md#def-fliso3-s-orbit): the sentence of the text before Lemma 10.8 on `V_ℂ^reg / W`: the structure is a complex manifold, the quotient map is locally biholomorphic, and each other structure (carried by a homeomorphism `σ`) with this property is the same one.
- [`FLISO3.S_flat`](VERIFY-DEFINITIONS.md#def-fliso3-s-flat): Lemma VI.38, parts (1), (2), (3), (4), for each real form `R`.
- [`FLISO3.S_gen`](VERIFY-DEFINITIONS.md#def-fliso3-s-gen): Proposition VI.14.
- [`FLISO3.S_sheet`](VERIFY-DEFINITIONS.md#def-fliso3-s-sheet): Theorem VI.43, with the data of the print: `p` = the edge functions `p_j` before the choice of the positive factors `s_j`, `Norm` = the printed choice of the factors, `MR` = the printed real form, `V` = the maps `G_C`.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`FLISO3.S_hol`](VERIFY-DEFINITIONS.md#def-fliso3-s-hol): Theorem 10.9.
- [`FLISO3.S_glue`](VERIFY-DEFINITIONS.md#def-fliso3-s-glue): Proposition VI.39, for the maps `G_C` (the family `V`).
- [`FLISO3.S_BRstep`](VERIFY-DEFINITIONS.md#def-fliso3-s-brstep): the step of Remark 10.12: let `z = p''` be a point of `U(C, A)`, let the cluster `D` contain `supp ψ'` for `z' = p'`, and let `q_D(φ') + i ψ'|_D = G^{DC} w_C(p'')`; then `p' = p''`.
- [`FLISO3.S_loop`](VERIFY-DEFINITIONS.md#def-fliso3-s-loop): Lemma VI.41: the path, the continued germ on it (it exists, and each continued germ has the printed values and the printed end), and the second part for `n ≥ 2`.
- [`FLISO3.S_charts`](VERIFY-DEFINITIONS.md#def-fliso3-s-charts): Lemma 10.8. First line: the numbers `K_ab` are well defined.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_10_9_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_10_9_b
#print FLISO3.UNIT_FLISO3
#print axioms ClusterFan.Theorem_10_9_b
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Fliso3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-22"></a>
### 1.22 Geometry paper: Theorem C, the complex structures

**1. Informal statement.** The printed text is in entry 1.20. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Theorem_10_9_c`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_10_9_c : CLMFD.UNIT_CLMFD

def CLMFD.UNIT_CLMFD : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  (∀ (e : ↑(CLCHART.Reg cs)) (g : W), g • e = e → g = 1) ∧
    (IsManifold (modelWithCornersSelf ℂ (B → ℂ)) ⊤ ↑(CLCHART.Reg cs) ∧
        ∀ c ∈ atlas (B → ℂ) ↑(CLCHART.Reg cs),
          c.source = Set.univ ∧ ∀ (e : ↑(CLCHART.Reg cs)), ↑c e = CLFOLDOPP.vc cs ↑e) ∧
      (IsManifold (modelWithCornersSelf ℂ (B → ℂ)) ⊤ (CLFOLDOPP.Orb cs) ∧
          T2Space (CLFOLDOPP.Orb cs) ∧
            SecondCountableTopology (CLFOLDOPP.Orb cs) ∧
              IsLocalDiffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) ⊤
                  (CLFOLDOPP.oc cs) ∧
                ∀ (F N : Type) [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace ℂ F]
                  [inst_6 : TopologicalSpace N] [inst_7 : ChartedSpace F N] (f : CLFOLDOPP.Orb cs → N)
                  (e : ↑(CLCHART.Reg cs)),
                  ContMDiffAt (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ F) ⊤ f (CLFOLDOPP.oc cs e) ↔
                    ContMDiffAt (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ F) ⊤ (f ∘ CLFOLDOPP.oc cs)
                      e) ∧
        (∀ (χ : F16.Bicolouring cs) (hM : F16.IsIrreducible M),
            (IsManifold (modelWithCornersSelf ℂ (B → ℂ)) ⊤ ↑(CLHALF.CS χ) ∧
                T2Space ↑(CLHALF.CS χ) ∧
                  SecondCountableTopology ↑(CLHALF.CS χ) ∧
                    (∀ (c : OpenPartialHomeomorph (↑(CLHALF.CS χ)) (B → ℂ)),
                        c ∈ atlas (B → ℂ) ↑(CLHALF.CS χ) ↔ ∃ (α : CLHALF.Idx χ), c = CLMFD.sCh χ hM α) ∧
                      ∀ (α : CLHALF.Idx χ),
                        (CLMFD.sCh χ hM α).source = {s : ↑(CLHALF.CS χ) | ↑s ∈ CLHALF.Ut χ α} ∧
                          ∀ (s : ↑(CLHALF.CS χ)), ↑(CLMFD.sCh χ hM α) s = CLHALF.wm χ α ↑s) ∧
              (∀ (Φ : CLFOLDOPP.Orb cs ≃ₜ ↑(CLHALF.CS χ)),
                  CLFOLDOPP.IsPer cs χ Φ ↔
                    ContMDiff (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) ⊤ ⇑Φ ∧
                      ContMDiff (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) ⊤ ⇑Φ.symm ∧
                        CLMFD.SolCoord cs χ ⇑Φ) ∧
                (CLFOLDOPP.HolForm cs χ ↔
                  ∃ (Ψ :
                    Diffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) (CLFOLDOPP.Orb cs)
                      ↑(CLHALF.CS χ) ⊤),
                    CLMFD.SolCoord cs χ ⇑Ψ)) ∧
          ∀ (χ : F16.Bicolouring cs) (a b : B),
            a ≠ b →
              (∀ (i : B), i = a ∨ i = b) →
                3 ≤ M.M a b →
                  ∃ (hM : F16.IsIrreducible M) (Ψ :
                    Diffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) (CLFOLDOPP.Orb cs)
                      ↑(CLHALF.CS χ) ⊤),
                    CLMFD.SolCoord cs χ ⇑Ψ
```

**4. The definitions, in words.** This theorem describes the two complex structures that the statement of Theorem C uses, so that a reader can compare them with the text: the action on `V_ℂ^reg` is free; `V_ℂ^reg` and the quotient are complex manifolds, the quotient is a Hausdorff space with a countable base, and the quotient map is locally biholomorphic; the atlas of the cluster stability space is the set of the printed charts.

The project definitions that the statement names:

- [`CLFOLDOPP.IsPer`](VERIFY-DEFINITIONS.md#def-clfoldopp-isper): The homeomorphism `Φ : V_ℂ^reg / W → S` is a period map: near each regular point `e`, for each flat chart `w_α` at `Φ[e]`, the map `w_α ∘ Φ` is a map `G` of `z` that is holomorphic with an invertible derivative, and the elements of `Sol(W)` near `e` are exactly the linear combinations of the coordinates of `G`.
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc): The orbit of a regular point.
- [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc): A point of `V_ℂ`, given as a pair (real part, imaginary part), as a complex coordinate vector.
- [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut): The open set `U(C, B)`: `B ⊆ supp y`, and `q_C(x)_a > 0` for all `a ∈ C - B`.
- [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg): The complement of the complexified reflecting hyperplanes: no reflection of `W` fixes the point.
- [`CLMFD.sCharted`](VERIFY-DEFINITIONS.md#def-clmfd-scharted): the complex structure of `S`: the atlas is the set of the flat charts `(U_α, w_α)`.
- [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs): The cluster stability space `S` in the space `X × X`: some cluster has all its coordinates `q_c(x)_i + i q_c(y)_i` in the half-plane `{z ≠ 0, 0 ≤ arg z < π}`.
- [`CLMFD.instChartedSpaceForallComplexElemVCReg`](VERIFY-DEFINITIONS.md#def-clmfd-instchartedspaceforallcomplexelemvcreg): the complex structure of `V_ℂ^reg`: one chart, the coordinates `vc` of a vector of `V_ℂ` in the basis of the simple roots.
- [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt): The set `𝒯` of the functions `φ ≥ 0` on the set of labels whose support consists of pairwise compatible labels.
- [`CLHALF.wm`](VERIFY-DEFINITIONS.md#def-clhalf-wm): The chart `w_C(x, y) = q_C(x) + i q̄_C(y)`; `q̄_C` is the chart of `C` for the opposite colouring.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`CLMFD.sCh`](VERIFY-DEFINITIONS.md#def-clmfd-sch): the flat chart `(U_α, w_α)` of `S`.
- [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb): The orbit space `V_ℂ^reg / W`.
- [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc): `V_ℂ = V + iV`, a pair `(real part, imaginary part)` in the coordinates of the simple roots, with the product topology.
- [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl): The labels.
- [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc)
- [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx): The names of the charts: a cluster `C` with a list `c`, and a set `β` of positions (the subset `{c i : i ∈ β}` of `C`).
- [`CLFOLDOPP.HolForm`](VERIFY-DEFINITIONS.md#def-clfoldopp-holform): `(I)_W`: some biholomorphic map `Φ : V_ℂ^reg / W → S` has the functions of `Sol(W)` as the pullbacks of the flat functions.
- [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg)
- [`CLMFD.SolCoord`](VERIFY-DEFINITIONS.md#def-clmfd-solcoord): the chart coordinates of the map `Ψ : V_ℂ^reg / W → S` are period functions: near each regular point `e`, for each flat chart `w_α` at `Ψ[e]`, each coordinate of `w_α(Ψ[z])` is an element of `Sol(W)` near `e`.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_10_9_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_10_9_c
#print CLMFD.UNIT_CLMFD
#print axioms ClusterFan.Theorem_10_9_c
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Clmfd.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-23"></a>
### 1.23 Geometry paper: Theorem C, the system of differential equations

**1. Informal statement.** The printed text is in entry 1.20. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Theorem_10_9_d`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_10_9_d : CLSOL.UNIT_CLSOL

def CLSOL.UNIT_CLSOL : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (U : Set (B → ℂ)),
      IsOpen U →
        Convex ℝ U →
          U.Nonempty →
            CLSOL.NoMirror cs U →
              ∃ (S : Submodule ℂ ((B → ℂ) → ℂ)),
                ↑S = CLSOL.SolSet cs χ U ∧
                  Module.finrank ℂ ↥S = Fintype.card B ∧
                    (∀ z₀ ∈ U,
                        Set.BijOn (fun (f : (B → ℂ) → ℂ) ↦ ↑f) (CLSOL.SolSet cs χ U)
                            {g : (nhds z₀).Germ ℂ | ∃ (f : (B → ℂ) → ℂ), CLFOLDOPP.IsSol cs χ f z₀ ∧ g = ↑f} ∧
                          Set.BijOn (fun (f : (B → ℂ) → ℂ) ↦ fderiv ℂ f z₀) (CLSOL.SolSet cs χ U) Set.univ ∧
                            ∀ f ∈ CLSOL.SolSet cs χ U, fderiv ℂ f z₀ = 0 → f = 0) ∧
                      ∀ (p : Module.Basis B ℂ ↥S),
                        ∃ (c : ℂ),
                          c ≠ 0 ∧
                            ∀ z ∈ U,
                              (Matrix.of fun (i k : B) ↦ (fderiv ℂ (↑(p i)) z) (Pi.single k 1)).det =
                                c * ∏ u : VIII10A.Lbl cs, if F16.IsNonneg ↑u then (CLFOLDOPP.pr M ↑u) z else 1
```

**4. The definitions, in words.** On a convex open set without mirrors the solutions of the system form a complex vector space of dimension `n`. A solution is determined by its germ and by its first derivative at one point, and each first derivative occurs. The determinant of the first derivatives of a basis is a constant, not zero, times the product of the positive roots.

The project definitions that the statement names:

- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`CLSOL.SolSet`](VERIFY-DEFINITIONS.md#def-clsol-solset)
- [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos): the positive roots `σ(u) α_i` (`u ∈ W`, `i ∈ B`) with every coefficient `≥ 0`, as a `Finset`: the image of the finite set `W × B`, filtered, union the image of `B`.
- [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr): The linear form `z ↦ (u, z)` on `V_ℂ` for a real vector `u`; `z` has its coordinates in the basis of the simple roots, and `( , )` is the complex bilinear extension of the reflection form (the roots have length 1).
- [`CLSOL.NoMirror`](VERIFY-DEFINITIONS.md#def-clsol-nomirror): `U` has no mirror points: no form of a positive root vanishes at a point of `U`.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl): The labels.
- [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg): `v` is nonnegative: every coefficient of `v` in the basis of simple roots is `≥ 0`.
- [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol): `f ∈ Sol(W)` near `z₀`: `f` is holomorphic near `z₀`, and near `z₀` `d_ξ d_η f = ∑_u ((u, ξ) (u, η) / (u, z)) d_u f` (sum over the positive roots `u`, of length 1) and `d_z f = ((h + 2) / 2) f`.

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_10_9_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `IsOpen U`, `Convex ℝ U`, `U.Nonempty`, `CLSOL.NoMirror cs U`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_10_9_d
#print CLSOL.UNIT_CLSOL
#print axioms ClusterFan.Theorem_10_9_d
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Clsol.lean`, with a hand proof and a fidelity statement in the comments.

<a id="entry-1-24"></a>
### 1.24 Geometry paper: Theorem C, the atlas of Bridgeland and Ruddat

**1. Informal statement.** The printed text is in entry 1.20. This Lean theorem is the part that the heading names.

**2. Lean theorem.** `ClusterFan.Theorem_10_9_e`, in the file `ClusterFan/Statements.lean`.

**3. Exact Lean statement**, printed by Lean. The type of the theorem is the name of a proposition, and the second part is this proposition:

```lean
theorem ClusterFan.Theorem_10_9_e : BRCHART.UNIT_BRCHART

def BRCHART.UNIT_BRCHART : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs)
  (A : CLCHART.TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀),
  (∀ (i j : B), A.v s₀ (o₀ i) (o₀ j) = CLCHART.v0 χ i j) →
    ((∀ (a s : A.V), ∃! μ : (A.I a → ℝ) →ₗ[ℝ] A.I s → ℝ, BRCHART.IsMu A (BRCHART.sig A s) a s μ) ∧
        (∀ τ ∈ BRCHART.Sig A,
            ∀ (a : A.V),
              τ ⊆ BRCHART.sig A a →
                ∃ (h : Quotient (BRCHART.glue A τ) ≃ₜ (A.I a → ℝ) ⧸ BRCHART.spn A a τ),
                  ∀ (x : A.X), h (BRCHART.qt A τ x) = (BRCHART.spn A a τ).mkQ (↑x a)) ∧
          ∀ τ ∈ BRCHART.Sig A,
            ∀ (s : A.V),
              τ ⊆ BRCHART.sig A s →
                IsOpen (BRCHART.U A (BRCHART.sig A s) τ) ∧
                  BRCHART.U A (BRCHART.sig A s) τ ⊆ A.S ∧
                    (∃ (w : A.X × A.X → A.I s → ℂ), BRCHART.IsVarpi A s τ w) ∧
                      ∀ (w w' : A.X × A.X → A.I s → ℂ),
                        BRCHART.IsVarpi A s τ w →
                          BRCHART.IsVarpi A s τ w' → Set.EqOn w w' (BRCHART.U A (BRCHART.sig A s) τ)) ∧
      (∀ p ∈ A.S, ∃ (s : A.V), ∃ τ ∈ BRCHART.Sig A, τ ⊆ BRCHART.sig A s ∧ p ∈ BRCHART.U A (BRCHART.sig A s) τ) ∧
        (∀ τ ∈ BRCHART.Sig A,
            ∀ (s : A.V),
              τ ⊆ BRCHART.sig A s →
                Nonempty (B ≃ A.I s) ∧
                  ∀ (o : B ≃ A.I s),
                    ∃ (e : OpenPartialHomeomorph (↑A.S) (B → ℂ)) (w : A.X × A.X → A.I s → ℂ),
                      BRCHART.IsChart A e ∧
                        BRCHART.IsVarpi A s τ w ∧
                          e.source = {p : ↑A.S | ↑p ∈ BRCHART.U A (BRCHART.sig A s) τ} ∧
                            ∀ p ∈ e.source, ∀ (i : B), ↑e p i = w (↑p) (o i)) ∧
          (∃ (c : ChartedSpace (B → ℂ) ↑A.S), BRCHART.IsAtlas A c) ∧
            ∀ (c : ChartedSpace (B → ℂ) ↑A.S),
              BRCHART.IsAtlas A c →
                IsManifold (modelWithCornersSelf ℂ (B → ℂ)) ⊤ ↑A.S ∧
                  (∀ (T : ↑(VIII10A.TT χ) ≃ₜ A.X),
                      JOIN68.IsTheta cs χ A s₀ o₀ T →
                        (∃ (Θ :
                            Diffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ))
                              ↑(CLHALF.CS χ) ↑A.S ⊤),
                            ∀ (z : ↑(CLHALF.CS χ)), ↑(Θ z) = (T (↑z).1, T (↑z).2)) ∧
                          ∀ (e : OpenPartialHomeomorph (↑A.S) (B → ℂ)),
                            BRCHART.IsChart A e ↔
                              ∃ (α : CLHALF.Idx χ),
                                (∀ (z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) (h : (T z.1, T z.2) ∈ A.S),
                                    ⟨(T z.1, T z.2), h⟩ ∈ e.source ↔ z ∈ CLHALF.Ut χ α) ∧
                                  ∀ z ∈ CLHALF.Ut χ α,
                                    ∀ (h : (T z.1, T z.2) ∈ A.S), ↑e ⟨(T z.1, T z.2), h⟩ = CLHALF.wm χ α z) ∧
                    Nonempty
                      (Diffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ))
                        (CLFOLDOPP.Orb cs) ↑A.S ⊤)
```

**4. The definitions, in words.** For each exchange graph that belongs to `W`, the charts of the source, defined by its own rule, exist and form an atlas of a complex manifold on `A.S`, and this complex manifold is isomorphic to `V_ℂ^reg/W`.

The project definitions that the statement names:

- [`BRCHART.U`](VERIFY-DEFINITIONS.md#def-brchart-u): Section 8.1: `U(σ, τ) = {(x, y) : q_τ(x) ∈ int(q_τ(σ)) and y ∈ star⁰(τ)}`.
- [`JOIN68.IsTheta`](VERIFY-DEFINITIONS.md#def-join68-istheta): `ϑ`: the homeomorphism with `φ(κ₀) ∘ ϑ = q_O`, for the cluster `O` of the negative simple roots.
- [`BRCHART.glue`](VERIFY-DEFINITIONS.md#def-brchart-glue): Section 7.1, diagrams (38), (39): the space `X/⟨τ⟩`, glued from the quotients `ℝ^(I(s)) / ⟨τ(s)⟩` for the vertices `s` with `τ ⊆ σ^s`.
- [`CLCHART.v0`](VERIFY-DEFINITIONS.md#def-clchart-v0): The bipartite matrix of the colouring: `2 cos(π/m_ij)` from white (`false`) to black (`true`), the negative from black to white.
- [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`BRCHART.sig`](VERIFY-DEFINITIONS.md#def-brchart-sig): Formula (17): the maximal tropical cone `σ^a = φ(a)⁻¹(ℝ_(≥0)^(I(a)))`.
- [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex): the topology of the tropical cluster space: a point is the family of its coordinates in all charts, with the topology of the product.
- [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut): The open set `U(C, B)`: `B ⊆ supp y`, and `q_C(x)_a > 0` for all `a ∈ C - B`.
- [`BRCHART.spn`](VERIFY-DEFINITIONS.md#def-brchart-spn): Section 7.1: the subspace `⟨τ(s)⟩ ⊆ ℝ^(I(s))` spanned by `τ(s)`.
- [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x): The tropical cluster space: the copies of `ℝ^{I(s)}` glued by the transition maps; a point is the family of its coordinates in all charts.
- [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg): The complement of the complexified reflecting hyperplanes: no reflection of `W` fixes the point.
- [`CLMFD.sCharted`](VERIFY-DEFINITIONS.md#def-clmfd-scharted): the complex structure of `S`: the atlas is the set of the flat charts `(U_α, w_α)`.
- [`BRCHART.IsVarpi`](VERIFY-DEFINITIONS.md#def-brchart-isvarpi): Lemma 8.3 and formula (41): `w` is the map `ϖ(σ, τ) : U(σ, τ) → ℂ^(I(s))` for `σ = σ^s`: (The values of `w` outside `U(σ, τ)` have no meaning.).
- [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs): The cluster stability space `S` in the space `X × X`: some cluster has all its coordinates `q_c(x)_i + i q_c(y)_i` in the half-plane `{z ≠ 0, 0 ≤ arg z < π}`.
- [`CLMFD.instChartedSpaceForallComplexElemVCReg`](VERIFY-DEFINITIONS.md#def-clmfd-instchartedspaceforallcomplexelemvcreg): the complex structure of `V_ℂ^reg`: one chart, the coordinates `vc` of a vector of `V_ℂ` in the basis of the simple roots.
- [`BRCHART.IsAtlas`](VERIFY-DEFINITIONS.md#def-brchart-isatlas): The structure of a space with charts on `𝒮` whose atlas is the set of the charts of the source, Section 8.3 (with all numberings of the coordinates).
- [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas): The tropical data of an exchange graph (Bridgeland-Ruddat, Definition 2.1 and Section 3.3): vertices `V`, the edges `I s` at the vertex `s`, exchange matrices `v`, end points `tgt`, edge bijections `ρ`, and the transition maps `φ s t = φ_{ℝ^t}(s, t)` with the cocycle rule; mutation rules on each edge; the graph is connected.
- [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s): The cluster stability space (Bridgeland-Ruddat, Definition 8.1): the points `(x, y)` of `X × X` such that at some vertex `a` all coordinates of `φ(a)(x) + i φ(a)(y)` lie in the semi-closed half-plane.
- [`BRCHART.qt`](VERIFY-DEFINITIONS.md#def-brchart-qt): Diagram (39): the map `q_τ : X → X/⟨τ⟩`.
- [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt): The set `𝒯` of the functions `φ ≥ 0` on the set of labels whose support consists of pairwise compatible labels.
- [`CLHALF.wm`](VERIFY-DEFINITIONS.md#def-clhalf-wm): The chart `w_C(x, y) = q_C(x) + i q̄_C(y)`; `q̄_C` is the chart of `C` for the opposite colouring.
- [`BRCHART.IsChart`](VERIFY-DEFINITIONS.md#def-brchart-ischart): Section 8.3: `e` is a chart `ϖ(σ, τ)` on the subset `U(σ, τ)` of `𝒮`, for cones `τ ⊆ σ` in `Σ` with `σ = σ^s` maximal.
- [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb): The orbit space `V_ℂ^reg / W`.
- [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc): `V_ℂ = V + iV`, a pair `(real part, imaginary part)` in the coordinates of the simple roots, with the product topology.
- [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl): The labels.
- [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc)
- [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx): The names of the charts: a cluster `C` with a list `c`, and a set `β` of positions (the subset `{c i : i ∈ β}` of `C`).
- [`BRCHART.IsMu`](VERIFY-DEFINITIONS.md#def-brchart-ismu): Formula (19), Section 5.1: `μ` is the linear map `μ_σ(s₁, s₂) : ℝ^(I(s₁)) → ℝ^(I(s₂))` that extends `φ(s₁, s₂) : σ(s₁) → σ(s₂)`.
- [`BRCHART.Sig`](VERIFY-DEFINITIONS.md#def-brchart-sig-2): Section 4.3: the tropical fan `Σ`, the set of the tropical cones; a tropical cone is a face of a maximal tropical cone.
- [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg)

**5. Output of `#print axioms`:**

```text
'ClusterFan.Theorem_10_9_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `∀ (i j : B), A.v s₀ (o₀ i) (o₀ j) = CLCHART.v0 χ i j`.

**7. Commit and toolchain.** Release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>; `git rev-parse 'cluster-fan-v1.5^{commit}'` prints its commit (Section 4). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import ClusterFan.Statements
#check @ClusterFan.Theorem_10_9_e
#print BRCHART.UNIT_BRCHART
#print axioms ClusterFan.Theorem_10_9_e
EOF
lake env lean .lake/look.lean
```

**Proof.** The proof is in `Library/Steps/Brchart.lean`, with a hand proof and a fidelity statement in the comments.

## 2. The other statements

They are in [`VERIFY-FAN.md`](VERIFY-FAN.md) and [`VERIFY-GEOMETRY.md`](VERIFY-GEOMETRY.md), one entry for each numbered statement, with the exact Lean statements. The printed texts are in `ClusterFan/CORRESPONDENCE.md`.

## 3. The definitions

- [`VERIFY-DEFINITIONS-2.md`](VERIFY-DEFINITIONS-2.md): 759 definitions
- [`VERIFY-DEFINITIONS-3.md`](VERIFY-DEFINITIONS-3.md): 755 definitions
- [`VERIFY-DEFINITIONS-4.md`](VERIFY-DEFINITIONS-4.md): 165 definitions
- [`VERIFY-DEFINITIONS-5.md`](VERIFY-DEFINITIONS-5.md): 16 definitions, new in `cluster-fan-v1.2`
- [`VERIFY-DEFINITIONS-6.md`](VERIFY-DEFINITIONS-6.md): 31 definitions, new in `cluster-fan-v1.3`
- [`VERIFY-DEFINITIONS-7.md`](VERIFY-DEFINITIONS-7.md): 35 definitions, new in this release
- [`VERIFY-DEFINITIONS.md`](VERIFY-DEFINITIONS.md): 443 definitions

Each definition names the definitions that it uses in turn.

## 4. Commit, toolchain and versions

| What | Value |
|---|---|
| Release tag | `cluster-fan-v1.5` |
| Lean toolchain | `leanprover/lean4:v4.36.0-rc1` |
| Mathlib | `957aaac3eedba59f06dde6e25469a7a0c556097c` |
| Address | <https://github.com/latitude441/cluster-fan-lean> |

All packages, from `lake-manifest.json`:

| Package | Commit |
|---|---|
| mathlib | `957aaac3eedba59f06dde6e25469a7a0c556097c` |
| plausible | `c2d7840c65673533e15b499f25beecdc6227f7d8` |
| LeanSearchClient | `9d39f9bb0c30aa2f6200808805ff16e6ce950890` |
| importGraph | `19a8e822bfeace1ae4e090045aad81e0c930e6cf` |
| proofwidgets | `eef6bb95363c38103535ac2df08b6bb141f0a764` |
| aesop | `29c64c56cc38211d39b306db2df11701e3d3de11` |
| Qq | `6d26f8bb4b2bb78f929ad160feac508866821316` |
| batteries | `8e746d768c73b716c7d4bc07bd8e73f2a75bdb60` |
| Cli | `34d2efffcb6dc8d5f3537cf6a7f88bfaa999ec49` |

**The commit of this release.** A file cannot contain the hash of its own commit. So the hash is not here, and you check it in two steps.

1. Ask git for the commit of the tag. If you have the hash from another source, compare the two:

```bash
git rev-parse 'cluster-fan-v1.5^{commit}'
```

2. Compare the files with this guide. The guides lie outside the three folders of Lean files, so they can hold the hashes. The command must print exactly the lines below:

```bash
for f in check.sh compare.sh compare-new.sh replay-seven.sh lakefile.toml lake-manifest.json lean-toolchain Library ClusterFan compare; do echo "$(git rev-parse "cluster-fan-v1.5:$f")  $f"; done
```

```text
094e576ef6d1e508447ea083129305badae11003  check.sh
4a7ebae49abd495f38779381360c6c12d563393f  compare.sh
4feb18d4a81481977eb7f32a09a798a9c199db73  compare-new.sh
c990b253aec9e98bb2d71a52bd9ce4168f8779fc  replay-seven.sh
b56dacbf6a9e4ea0b2567ad4c70fe6ba237c958c  lakefile.toml
406cb32a14637cc03579ccd4f65184d767342f83  lake-manifest.json
2afd38716ad6182657562d3dac3c98461c1385f2  lean-toolchain
d85ca997a95aff361c32dd723bbc1c95863950c3  Library
4421f44da841fc2c4e884bcea0623aa13d0354e7  ClusterFan
e8dd1f69febcf33a75b0c4e9a79514f276c4c11d  compare
```

If step 2 agrees, the Lean files, the settings and the scripts are the ones that this guide describes. Run it before you build. Only the commit hash covers the guides, `README.md`, `CITATION.cff` and the licences. A later revision gets a new tag; a published tag is not moved.

## 5. How to repeat the check

You need Linux, `git`, `curl` and `bash`. We ran the scripts on Linux only. On macOS they would need the GNU versions of `sed` and `grep`; we did not try this.

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y     # elan, the installer of Lean; without -y it asks questions
. "$HOME/.elan/env"                                                 # puts lake and lean on the PATH of this shell
git clone https://github.com/latitude441/cluster-fan-lean
cd cluster-fan-lean
git checkout cluster-fan-v1.5
# now compare the hashes of Section 4
lake exe cache get                          # compiled Mathlib
LEAN_NUM_THREADS=8 bash check.sh            # 8 threads; without this variable Lean uses all cores
```

The last line must be `CHECK PASS: ClusterFan`. The script builds the statements and the library, lists the axioms of 494 theorems, and compares the list with `ClusterFan/AXIOMS.txt`. It does not compare the statements with this guide. If somebody makes a statement weaker and Lean still accepts the proof, `check.sh` can pass. The hashes of Section 4 show such a change, and also the output of the commands in part 8 of each entry.

**Before you start: what the check needs.** These are the figures of the build of `cluster-fan-v1.1` from an empty state, with 8 threads on 8 fixed cores of a shared server (AMD EPYC 9655P). The figures do not include the 7 files that were new in `cluster-fan-v1.2`, the 7 files that were new in `cluster-fan-v1.3`, the 14 files that were new in `cluster-fan-v1.4` and the 21 files that are new in this release.

| What | Figure |
|---|---|
| Memory | **about 42 GB for one file.** One Lean process, for `Library/Steps/Rem3.lean`, reached 42.5 GB of resident memory, which includes the Mathlib files that it maps. We measured the memory only in the last 12 minutes of the build; the largest other process there reached 10.3 GB. We recommend a machine with 64 GB |
| Time | 1 hour 38 minutes for `check.sh` after the Mathlib cache was in place; the sum over all files is 9.6 hours. The slowest files are `Library/Steps/Rem3.lean` and `Library/Steps/P6h34t.lean`, with 23 minutes each. The first of them runs almost alone at the end, so more threads help little there |
| Disk | keep 30 GB free: Mathlib and its packages 7.8 GB, the Lean toolchain 3.2 GB, the download cache about 0.5 GB, and the build folder about 13 GB. The last figure is an estimate: 5.3 GB were measured, without the files `*.setup.json` (up to 6.6 MB for each module), which our run emptied to save disk |

`LEAN_NUM_THREADS=2 bash check.sh` uses two threads. It lowers the sum of the memory, but not the 42 GB of the one file. With less memory you can build a part: `lake build ClusterFan.Separate` does not need that file, and it has the eight main theorems of `ClusterFan/Solution.lean`. One file of the library with all that it imports is `lake build Library.Steps.Onemapone`, for example (Lemma 8.4 of the fan paper for `m = 1`). Such a part is not the full check.

**`cluster-fan-v1.1` was built from an empty state.** On 28 December 2026 we ran `check.sh` on the files of that tag (commit `72a9603ea85d8f052d4cd3590fa86808aa4ab1f3`), with no compiled file of `Library/` or `ClusterFan/` at the start. Lean compiled all 2,576 files and reused none. The script ended after 1 hour 38 minutes with exit code 0 and these lines:

```text
Build completed successfully (23312 jobs).
step 2: axioms
443 theorems, only the axioms propext, Classical.choice, Quot.sound
step 3: ClusterFan/AXIOMS.txt
CHECK PASS: ClusterFan
```

Mathlib and its packages were the compiled files of the Mathlib cache; we did not build them ourselves.

**`cluster-fan-v1.2` was built on top of that build.** On the same day Lean compiled its 7 new files of `Library/`, `ClusterFan/Statements.lean` and `ClusterFan/Separate.lean`, and `check.sh` passed with 457 theorems.

**`cluster-fan-v1.3` was built on top of that build.** On 29 December 2026 we ran `check.sh` in the same folder on the files of that release. Lean compiled the 7 new files of `Library/Uniform/` and `ClusterFan/Separate.lean`; the other 2,582 files are the same as in `cluster-fan-v1.2` and were not compiled again. The script ended with exit code 0: 468 theorems, only the three standard axioms, `CHECK PASS: ClusterFan`. As a test we gave Lean three false statements with the proofs of new theorems: Lemma 6.4 of the geometry paper with 21 in the place of 20, the negation of `Uniform_A3`, and Lemma 5.4 with a function that is not strictly convex. Lean refused all three, and it accepted true statements in the same form. For `cluster-fan-v1.2` we made such a test with two false statements, and Lean refused both. Lean printed the statements of the 11 theorems that were new in `cluster-fan-v1.3` from the compiled files of that release, those of the 14 theorems that were new in `cluster-fan-v1.2` from the files of that release, and all other statements from those of `cluster-fan-v1.1`; no file that they depend on has changed since.

**`cluster-fan-v1.3` was also built from an empty state.** On 29 December 2026 `check.sh` ran on the files of that tag on another machine, with 8 threads and with no compiled file of `Library/` or `ClusterFan/` at the start. It ended after 1 hour 30 minutes with exit code 0, 468 theorems and `CHECK PASS: ClusterFan`. The largest process reached 42.5 GB, as before.

**`cluster-fan-v1.4` was built on top of these two builds of `cluster-fan-v1.3`, one on each machine, and not again from an empty state.** On 29 December 2026 we put the compiled files of `cluster-fan-v1.3` into a folder with the files of that release, built it there and ran `check.sh`. Lean compiled 54 files: the 14 new files, `ClusterFan/Statements.lean` and `ClusterFan/Separate.lean`, the three files of `Library/` with changed comments, and the 35 files of `Library/` that import them. The other 2,550 files are the same as in `cluster-fan-v1.3` and were not compiled again. On both machines the script ended with exit code 0: 477 theorems, only the three standard axioms, `CHECK PASS: ClusterFan`.

**`cluster-fan-v1.5` was built on top of the build of `cluster-fan-v1.4` on the second machine, and not again from an empty state.** On 29 December 2026 we put the compiled files of `cluster-fan-v1.4` into a folder with the files of this release, built it there and ran `check.sh`. Lean compiled 22 files: the 19 new files of `Library/`, the new files `ClusterFan/PrintedProofs.lean` and `ClusterFan/PresentNumbers.lean`, and `ClusterFan/Separate.lean`. The other 2,603 files are the same as in `cluster-fan-v1.4` and were not compiled again. The script ended with exit code 0: 494 theorems, only the three standard axioms, `CHECK PASS: ClusterFan`.

**`cluster-fan-v1`.** On 28 December 2026 `check.sh` passed on that release with 430 theorems.

**Optional: run the kernel again on the compiled files.** `leanchecker`, which is a part of the Lean toolchain, checks the compiled proofs of a module again with the Lean kernel. We ran it one module per call.

- *This release.* It passed (exit code 0) on the 22 modules that are new or changed: the 19 new modules of `Library/`, `ClusterFan.PrintedProofs`, `ClusterFan.PresentNumbers` and `ClusterFan.Separate`.
- *`cluster-fan-v1.4`.* It passed (exit code 0) on the 54 modules that Lean compiled for that release: the new files, `ClusterFan.Statements`, `ClusterFan.Separate`, and the three files with changed comments with all files that import them.
- *`cluster-fan-v1.3`, all modules.* On 29 December 2026 we ran `leanchecker` on the compiled files of that release, one module per call. It passed on 2,582 of the 2,590 modules. Seven of the others are the third-party files below, and one module declares nothing. `Library.Steps.Rem3` stopped at the first run, for a reason that we did not find, and passed at a second one. The Lean code of these files of `Library/` has not changed since, only the comments of three files.
- *`cluster-fan-v1.3`, a second kernel.* On the same compiled files the checker `nanoda`, which is a separate program, accepted the exported proofs of all 468 theorems of that release with all that they use.
- *`cluster-fan-v1.3`, before that.* It passed on the 8 modules that are new or changed since `cluster-fan-v1.2`: the 7 modules of `Library/Uniform/` and `ClusterFan.Separate`. Each call took between 6 and 16 seconds. It checks the declarations of the module itself and does not check its imports again. We set `ulimit -s unlimited` first; with the usual stack, one call on several modules together stopped with a segmentation fault.
- *`cluster-fan-v1.2`.* It passed on the 9 modules that were new or changed in that release, with up to 9.4 GB of memory.
- *`cluster-fan-v1.1`.* It passed on the 22 modules that were new or changed in that release.
- *The files of `cluster-fan-v1`.* It passed on 2,549 of the 2,556 modules, before the last change of these files, which was in comments only, and again on 134 modules after it.

On seven copied third-party files that are written in the `module` style `leanchecker` stops with a segmentation fault (return code 139), also when the file is run alone:

- `Library/ThirdParty/TauCeti/AlgebraicTopology/Cohomology/UniversalCoefficient.lean`
- `Library/ThirdParty/TauCeti/AlgebraicTopology/Disk.lean`
- `Library/ThirdParty/TauCeti/Analysis/Normed/Module/Ball.lean`
- `Library/ThirdParty/TauCeti/CategoryTheory/ObjectProperty.lean`
- `Library/ThirdParty/TauCeti/LinearAlgebra/BilinearForm/Isometry.lean`
- `Library/ThirdParty/TauCeti/Topology/PathSpace/Moore.lean`
- `Library/ThirdParty/TauCeti/Topology/UnitInterval.lean`

Ordinary copies of these seven files, with the `module` header words removed, pass. In the copy of `Moore.lean` four arguments `_` that stand for proofs are also written as `(by simp)`, in the `Monoid` instance of `MooreLoopSpace`; no statement changes. `bash replay-seven.sh`, run after `check.sh`, makes the copies and runs the check. `check.sh` itself does not run `leanchecker`.
The compiled `module` forms of the seven files, which other files of `Library/` import, therefore have the check of the Lean compiler but no replay of their own.

For one module, after the build:

```bash
LC="$(lake env lean --print-prefix)/bin/leanchecker"
lake env "$LC" Library.Steps.Fandet; echo "exit $?"
```

The last line must be `exit 0`. This is the same kernel, not an independent one. It finds a file in which something other than the kernel put a theorem.

## 6. What this does not show

**No program checks the meaning.** Lean shows that the statements follow from the definitions. Whether they say what the papers say is a question for a reader. `ClusterFan/CORRESPONDENCE.md` and `ClusterFan/WhatTheStatementsMean.md` are our answer; they are not a proof.

**Who wrote and who compared.** AI systems wrote the formal statements and the formal proofs. For the eight main theorems, as `Challenge.lean` states them, two AI readers of two model families compared the statement with the printed text and found a match (`ClusterFan/READERS.md`). For the other theorems the comparisons are as follows. For the 16 Lean theorems of the rows `N1` to `N16` of `CLAIMS.tsv`, an AI reader wrote down in words what the Lean statement says, before it saw the printed text, and then compared the two. The verdicts are in `CORRESPONDENCE.md`: SAME or STRONGER for each printed clause that the theorem covers, and no WEAKER and no DIFFERENT. That reader did not run Lean. It compared the definitions of the rays and of the fans, and it did not prove that they agree. For the 13 theorems of the rows `N17` to `N29`, which were new in `cluster-fan-v1.1`, AI readers wrote down what the Lean statements say from a file without the proofs, and found them faithful to a written claim. For the four theorems on the homotopy property the claim was wider: the readers found it only for the cases that the Lean statements list, and the fan paper prints it only for these cases. For `Rank_two_torus` one coordinate is a complex conjugate; the comment in Lean says so. The readers did not see the printed text of the two papers. For the 14 theorems of the rows `N30` to `N43`, which were new in `cluster-fan-v1.2`, two AI readers that had not written them compared the statements with the printed sentences, in a file without the proofs. The verdict is FAITHFUL, with a smaller scope in three places: `Linked_pairs` is for `m = 1` and only parts (3) and (4) of its lemma; `One_rotation` is for `m = 1`; and `Normal_fan_C3`, for (C3), is for a space that is not zero. The present text of Section 5.1 also assumes this; the text that the reader saw did not. The two theorems on the existence of the data (`Negative_simple_link_data`, `No_symmetric_polytope_data`) are not printed statements and have no verdict of their own. The readers did not run Lean; a script found the text of the new statements in the file that the second reader saw equal to the text in the proof files. For the 11 theorems of the rows `N44` to `N54`, which were new in `cluster-fan-v1.3`, an AI reader that had not written them wrote down what the Lean statements say, from a file without comments and proofs, before it saw the paper, and then compared. Six are FAITHFUL, two are STRONGER, and three are WEAKER than the printed statement: `Uniform_first_level` gives a set and not a polytope and does not have the sentence on all convex functions, `Uniform_polytopes` has two of the four statements of its theorem, and `Uniform_sufficiency` is for rank at least 3 and not for each group. Other theorems of the same entries have these parts; `CORRESPONDENCE.md` names them. That reader did not run Lean. For the 17 theorems of the rows `N60` to `N72`, which are new in this release, an AI reader that had not written them (a Claude model) read the statements without our names, comments and proofs. It wrote down what each statement says before it opened the printed text of that part of the items, and then compared the two. The 17 theorems were 25 items, because long theorems were divided. Without a mark among them were 10 items with a change of the meaning and 6 items in another form with the same meaning. The reader accepted the 25 items (20 EQUAL and 5 STRONGER) and the 6 items in another form, and it rejected the 10 altered items and named the altered place in each. This reading has limits. Each item named the part of the printed text that it claims. For `Printed_Propositions_5_7_to_5_10` this claim was a form of the propositions in our words. The items came in three parts, and a claim could occur in more than one part, so the reader had already seen some of the printed text when it read the second and the third part. It did not run Lean. `ClusterFan/READERS.md` has the altered items, and `CORRESPONDENCE.md` has the verdicts. For the other 415 Lean theorems no such reading was made for any release; `Colouring_exists` is one of them. No person has audited the statements. For the main theorems, please compare Section 1 with the papers yourself.

**Statements without a formal proof.** Each numbered claim of the two papers has a Lean theorem. Lemmas B.4, B.5 and B.6 of the geometry paper have one since this release. The questions of the papers are not claims, except the last sentence of Question 7.1 of the geometry paper, which has the theorem `No_symmetric_polytope`. The definitions have no proof.

**Unnumbered text.** Section 10.1 of the fan paper compares the complexes and the maps with earlier definitions. For each `m` the theorem `Section_10_1_complexes` compares the complex with that of Douvropoulos and Josuat-Vergès. For `m = 1` Lean has the comparison with the complex and the maps `R`, `S` and `SR` of Josuat-Vergès: `Remark_5_9_c`, `Remark_5_9_d` and `Remark_5_9_f`, in the entry of Remark 5.15. These theorems use the definitions of the two cited papers as the Lean files write them (`Library/Steps/PrintCmp.lean`, and `P1B.cpfJV`, `P4R61.rJV`, `P1C.sJV`, `P1C.srJV`). Lean cannot check that they are the definitions of those papers. All other Lean statements are about the complexes and the maps as the fan paper defines them. The facts (C1), (C2) and (C3) of Section 5.1 of the geometry paper have no number, but they have Lean theorems.

**Sentences on the literature.** Some remarks and examples compare a result with published work, and Lean does not state these sentences: Remark 5.15, Example 7.5, Question 13.4 and Example 13.6 of the fan paper, and Remark 8.9 of the geometry paper.

**A published theorem that is assumed.** Theorem 9.4 of T. Bridgeland and H. Ruddat (arXiv:2505.03433) is a named hypothesis in `Corollary_10_11_a` (Corollary 8.8 of the geometry paper), and again in `Remark_10_12_b` and `Remark_10_12_c` (Remark 8.9). It is `BRCHART.BridgelandRuddat94For`. In Lean, `Stab(D)/Br(D)` is a topological space, and its complex structure is any one for which the conclusion of the cited theorem holds. So Lean does not construct the complex structure of T. Bridgeland on this space, and the theorem does not say that it is the assumed one. If it were false, these theorems would show nothing. `Lemma_10_6` (Lemma 8.3) has one more clause than the printed lemma, and this clause assumes the topological form of the same theorem; the printed part of the lemma does not use it. `Mirror_lemma` has the printed part only and assumes nothing. `Complex_structure_printed` (Theorem 8.7) assumes the used clauses of Proposition A.13 of W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups* (doi 10.5281/zenodo.25704630), `PERIODCITE.FullPeriod`; the other theorems for Theorem 8.7 do not. No other theorem in the list assumes a published result.

**Theorems that say more, or are divided.** The Lean names have the numbers of an earlier version of the text, which was one paper. 85 of the 494 theorems do not belong to a numbered statement of the two present papers: 9 are for the facts (C1), (C2) and (C3) of the geometry paper, `Section_10_1_complexes` is for Section 10.1 of the fan paper, `Rank_two_torus` is a further fact on rank two, `Colouring_exists` says that a colouring exists, and the other 73 belong to that earlier version. `ClusterFan/CORRESPONDENCE.md` lists them. One printed statement can have several Lean theorems, and one Lean theorem can be a part of several printed statements.

**Printed proofs that are not formalized as the paper gives them.** Lean checks the formal proof and not the printed one. The file `ClusterFan/PROOF-ROUTES.tsv` has a row for each numbered statement of the two papers that is not a definition. The column `route` says how the formal proof compares with the printed one: `follows` (it has the printed steps), `partly` (a named printed step is replaced by another one) or `other` (another argument). The column `difference` names the step.

The rule of the list: each row judges the printed proof of this statement itself. If the print cites a lemma and the formal proof of this lemma is different, the difference counts in the row of the lemma and not here.

- *Fan paper.* Of 110 statements, 31 do not have the printed proof in Lean: 23 have `partly` and 8 have `other`.
- *Geometry paper.* Of the 44 statements that this paper itself proves, 10 do not have the printed proof in Lean; all 10 have `partly`. The file also names the statements that this paper takes from the fan paper.

For these rows Lean proves the statement, but it does not check the printed proof. Two AI readers made the list. The second one read the printed proof and the Lean code of each row before it saw the first list. The two differed on many rows, because the first one had used a wider meaning of `partly` and had often read only the comments. The second reader then decided these rows by the rule above. For this release an AI system changed 11 rows, for the new proofs: Theorem A, Lemma 4.6, Proposition 4.7, Theorems 4.10 and 4.11 and Proposition 5.7 of the fan paper, and Theorem C, Theorem 8.7 and Lemmas B.4, B.5 and B.6 of the geometry paper. If a statement has two formal proofs, the row judges the one that is nearer to the print. This system compared the printed proofs with the comments of the new files, and no second reader has checked these 11 rows. No person has checked the list, and it can have errors.

These points are not in the table:

- *Fan paper, Theorem B (1).* `Printed_Theorem_B_1` has the steps of the printed proof for `m = 1`, with these differences: a general theorem of the library on fans takes the place of the path in Step 1 and of the published criterion that the print cites; a wall that omits a vertex of the first copy is carried by `ζ` to a wall of the other kind; and Lemma 5.12 is used for one point only.
- *Geometry paper, Theorem 8.7 (Theorem C).* `Theorem_10_9_b` has another proof than the print: it constructs the map directly. `Complex_structure_printed` has the same conclusion and the steps of the print, with two differences: that the map is biholomorphic comes from the statement on the flat functions, and the rank 1 is not treated apart. The print uses Proposition A.13 and Lemma A.10 of the paper on Milnor fibres. Lemma A.10 is proved here for the level that is used. The used clauses of Proposition A.13 are a named hypothesis; the repository of that paper has a formal proof of them.
- *Geometry paper, Section 5.1.* The facts (C1), (C2) and (C3) have formal proofs. The proof of `Convexity_C1` is not the printed one, and that of `Convexity_C1_printed` is.

**Hand proofs.** Each of the 494 theorems has a hand proof in words and a fidelity statement in the comments of the proof file. The hand proof describes the main steps of the Lean proof, which can take another way than the printed proof. The fidelity statement compares the Lean statement with the printed one. AI systems wrote these texts, and AI readers checked a part of them. Lean does not check comments.

**What the check of the proofs trusts.** The kernel of Lean, the three standard axioms, the definitions of Mathlib, and the compiled Mathlib files that `lake exe cache get` downloads. To remove the last point, build Mathlib yourself. `leanchecker` is the same kernel. The checkers that `lake comparator` runs, and `nanoda` on the files of `cluster-fan-v1.3`, are separate programs (Section 5).

**Comparison of the statements with the proofs.** `ClusterFan/Challenge.lean` states the eight main theorems, each as one proposition, and `ClusterFan/Solution.lean` proves them. On 29 December 2026 we ran `bash compare.sh` on the Lean files of `cluster-fan-v1.4`; the eight statements, their proofs and all files that they use are the same in this release. The script writes the eight statements of `Challenge.lean` without their proofs into a file and runs `lake comparator`, which is a part of the Lean toolchain. This program compares the eight theorems with the statements of `Challenge.lean`, looks for other axioms, and gives the proofs, with all that they use, to further checkers. All eight statements agree, and the only axioms are the three standard ones. These checkers accepted the proofs with all that they use, 141,238 declarations in the count of `lean4lean`: the Lean kernel in its paranoid mode, `lean4lean`, `nanoda`, `con-leche`, `con-ron` and the default Lean kernel. As a test we gave the program the negation of Theorem A of the fan paper in the place of the statement, with the proof of `Solution.lean`; it refused. We ran the script two times, on two machines. On the first one we used the option `--inadvisably-no-sandbox`, because it did not have the program `bwrap`; the comparator prints for this case that the run is "not trustworthy". On the second one the sandbox was on. That machine does not let `bwrap` make a new `/proc`, so we started `bwrap` through a small script (the variable `COMPARATOR_BWRAP`) which gives it a private `/proc`, readable only; all other options were those of Lean. Both runs had the same result. To repeat it: `bash compare.sh` without an option starts `bwrap` (package `bubblewrap`), which needs unprivileged user namespaces. In most containers `bwrap` stops with "Creating new namespace failed: Operation not permitted"; then use a machine or a virtual machine that allows them, or `bash compare.sh --inadvisably-no-sandbox`.

**The statements that are new in this release.** The files `compare/NewStatementsSeparate.lean` and `compare/NewStatements.lean` state the 17 new theorems without proofs, 9 and 8 of them. They are in two groups, because the proof files of the two groups cannot be imported together. On 29 December 2026 we ran both groups of `compare-new.sh` on the Lean files of this release, at the same time, with the sandbox on and with the small script for `/proc` that is named above. All 17 statements agree with the proved theorems, and the only axioms are the three standard ones. The same six checkers accepted the proofs with all that they use: 59,864 declarations for the first group and 100,121 for the second one, in the count of `lean4lean`. As a test we gave the program three wrong statements with the true proofs, and it refused each of them: Fact (C1) with the two maximal cones exchanged in the hypothesis, the negation of `Printed_Theorem_B_1`, and `Mirror_lemma` with "in the space" in the place of "not in the space". To repeat the comparison: `bash compare-new.sh`.

`Challenge.lean` and the files of `compare/` use the definitions of `Library/`. They do not state the theorems from Mathlib alone. So the comparison shows that the proofs prove these statements, and you must still read the definitions.
