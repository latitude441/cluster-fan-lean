# Lean proofs for "A complete simplicial fan from pairs of clusters"

Lean 4 proofs of the theorems of the paper *A complete simplicial fan from pairs of clusters* by W. J. Cahill. This is the release `cluster-fan-v1.12` of https://github.com/latitude441/cluster-fan-lean.

- `Challenge.lean` states the three main theorems. Its only import is Mathlib, and it defines each object of the statements. Read this file to judge what is claimed.
- `Solution.lean` proves the same statements, under the same names.
- `ShortFan/` has the bridge from these definitions to the library (`Bridge.lean`) and the statements that are new in this paper.
- `ClusterFan/` and `Library/` are the library. They were written for a longer paper on the same subject, *Cluster parking functions and the doubled cluster fan* (January 2027), which also proves the three theorems. Names such as `ClusterFan.Lemma_3_12_a`, and the table `ClusterFan/CLAIMS.tsv`, have the numbers of a still earlier version; `ClusterFan/CORRESPONDENCE.md` and `ClusterFan/PAPERS.tsv` have those of the longer paper. In `ClusterFan/`, Theorem B is Theorem A of the present paper, and Theorem A is Theorem B. The table below has the numbers of the present paper. Where the pages in `ClusterFan/` name `check.sh`, `VERIFY.md` or another page that begins with `VERIFY`, they mean files of the release `cluster-fan-v1.5`, which was made for the longer paper, not the files of this release. A comment in `Library/Steps/Periodcite.lean` calls another paper, *Cluster parking complexes and Milnor fibres of reflection groups*, unpublished; the comment is older than January 2027, the date of that paper.
- `ClusterFan/` also has the theorems of a second paper, *Convex polytopes and cluster stability spaces from doubled cluster fans*, which the pages there call the geometry paper.
- `ClusterFan/PROOF-ROUTES.tsv` says for each theorem, lemma, proposition, corollary and example of the paper if the Lean proof follows the printed one, and names the step that differs. For Theorems A, B and C of the present paper this is the proof that `Solution.lean` uses. Some other statements have two Lean proofs; there the table says `follows` if one of them has the printed steps, and it names the second one as `other proof`. Its first column has the numbers of the present paper; all other numbers in it are those of the longer paper. An AI system made this table from the proofs of the longer paper and added the rows that are new. Several proofs are printed in a shorter form in the present paper, and nobody has compared these forms with the Lean proofs.

**Who wrote it.** AI systems (chiefly Claude of Anthropic, and GPT models of OpenAI used through Codex, with some use of Gemini and Grok in the same project) wrote the Lean statements and proofs, under the direction of the author. **The author compared the formal statements of the main theorems with the printed ones. No person has compared the other formal statements.** An AI reader who saw neither the paper nor the proofs wrote down in words what the five statements of `Challenge.lean` say. A second AI agent compared this with the printed paper on 31 December 2026 and reported that Theorems A, B and C agree with the print in each clause. For most of the other statements no such comparison was made; `ClusterFan/READERS.md` has the readings that were made for the longer paper.

**Toolchain.** `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

## How to repeat the check

```
lake exe cache get
lake build
lake comparator --config comparator.json
```

`VERIFY.md` has the expected output of each command and the file hashes. `bash check.sh` does all checks in one call. Section 4 of that page says what was run on this release.

`lake build` builds `Challenge`, `Solution` and `ShortFan`, and the part of the library that they use. `lake build Library ClusterFan` builds the rest of the library; most of the names that begin with `ClusterFan.` in the table below need it. Lean warns about `sorry` in `Challenge.lean`, because this file has statements without proofs; no other file has a `sorry`. The comparator checks that each statement of `Solution.lean` is the statement of `Challenge.lean`, that the proofs use only the axioms `propext`, `Quot.sound` and `Classical.choice`, and that the kernels accept the proofs.

## What is new in this release

Only texts changed, on 1 January 2027; the Lean files, `comparator.json`, `check.sh` and the build settings are those of `cluster-fan-v1.11`, byte for byte. The texts now say that the author compared the formal statements of the main theorems with the printed ones.

## What was new in `cluster-fan-v1.11`

Only texts changed; the Lean files, `comparator.json`, `check.sh` and the build settings are those of `cluster-fan-v1.10`, byte for byte. This page and `formalization.yaml` now say where the proofs of Theorems B and C that `Solution.lean` uses differ from the printed ones. In `ClusterFan/PROOF-ROUTES.tsv` the row of Theorem B (Theorem A of the longer paper) now says `partly`; in `cluster-fan-v1.10` it said `follows`, which is true only of a second proof that `Solution.lean` does not use. The rows of Theorem C (the Main Theorem and Theorem C of the longer paper) still say `partly`; they now describe the proof that `Solution.lean` uses, and before they described other proofs. So the table now lists 33 of the 110 results of the longer paper as proved in Lean by another proof, or with a step that is not the printed one.

## What was new in `cluster-fan-v1.10`

The five compared statements and the files `Challenge.lean` and `Solution.lean` are those of `cluster-fan-v1.9`.

- **Theorem 9.4 of Bridgeland and Ruddat for the quivers of type A, D and E, existence and isomorphism in one theorem**: `GINZHAT.comparison_exists`, in `ClusterFan/Completion.lean`. For every orientation of a connected simply laced Dynkin diagram a completion of the Ginzburg algebra exists. For each completion the simple objects, the complex structure on `Stab(D)/Br(D)`, an exchange graph with the matrix of the quiver at a vertex, and the complex structure on its cluster stability space exist; both spaces are complex manifolds, and they are isomorphic. `GINZHAT.cluster_comparison_completion` has the isomorphism for every choice of these data. This theorem is not Corollary 8.8 of the second paper, which is about `V_ℂ^reg/W`; the printed proof of the corollary cites it. The pages and the alias `GeometryPaper.Corollary_8_8_part8` list it with the corollary for this reason. The credit for Theorem 9.4 stays with Bridgeland and Ruddat (arXiv:2505.03433).
- **The hypotheses of this theorem and of Corollary 8.8 can be met**: `ClusterFan.Hypotheses.orientation` says that for every Coxeter matrix on a finite set the edges with label 3 have an orientation, so every simply laced diagram has one. Edges with a larger label get no arrow there. `ClusterFan.Hypotheses.oriented_system` gives the group, the diagram and an orientation in type `A_n` for each `n ≥ 1`. Both are in `ClusterFan/MainTheorems/Hypotheses.lean`.

These three theorems are not in `Challenge.lean`, and the comparison does not cover them. They are not printed statements of the two papers. On 1 January 2027 an AI reader put them into words from the Lean code without its comments, and then compared this with the text that was prepared for this page. It agreed with the text on the content of `GINZHAT.comparison_exists` and on `ClusterFan.Hypotheses.oriented_system`. It found two faults: the title called the first theorem Corollary 8.8, and the sentence on `ClusterFan.Hypotheses.orientation` did not say that only the edges with label 3 get an arrow. Both are corrected above. No person has made this comparison, and the reading has no comparison with the article of Bridgeland and Ruddat itself.

Of the Lean files, `ClusterFan/Completion.lean`, `ClusterFan/MainTheorems/Hypotheses.lean` and `ClusterFan/PresentNumbers.lean` changed; `check.sh` has one more name. The texts have these changes: they give January 2027 as the date of the papers, and no longer call the longer paper and the paper on Milnor fibres unpublished; `formalization.yaml` now says what the author knows of earlier work on the three main theorems; the pages in `ClusterFan/` say which of the two files `Challenge.lean` they mean (the eight main theorems of the two papers are in `ClusterFan/Challenge.lean`, and not in the file in the root folder); the licence pages say that the comments inside the `.lean` files are under the Apache License 2.0, as the code is; the rows of Proposition 4.9 and Lemma 4.10 in the table below and in `STATEMENT-MAP.tsv` now name the Lean theorems that have the printed case `m = 1`, which the rows of `cluster-fan-v1.9` did not name; and the entry of Theorem 9.7 in `ClusterFan/CORRESPONDENCE.md` and `ClusterFan/PAPERS.tsv` now says which clause has no Lean statement, where `cluster-fan-v1.9` said that the last sentence is a clause of `Theorem_7_11`; this page and `formalization.yaml` now say how the definition of the complex in `Challenge.lean` is related to the published one; `formalization.yaml` names the files that `Solution.lean` needs and that use `decide +kernel`, and its description of the fan no longer has the word "new"; and the row of Theorem C of the longer paper in `ClusterFan/PROOF-ROUTES.tsv` now names the steps for a reflection that differ from the print.

## What was new in `cluster-fan-v1.9`

The five compared statements and the files `Challenge.lean` and `Solution.lean` are those of `cluster-fan-v1.8`. Two printed statements that had a weaker Lean form now have theorems that cover them.

- **Proposition 5.7**, for every linked pair of facets: `SHORTFAN.real_points_all`, in `ShortFan/RealPointsAll.lean`. In `cluster-fan-v1.8` the last sentence was proved only for pairs whose first facet is `[C,1]_0`.
- **Corollary 8.8 of the second paper**: for every orientation `Q` of a connected simply laced Dynkin diagram, the complex manifolds `Stab(D)/Br(D)` and `V_ℂ^reg/W` are isomorphic. `GINZHAT.stab_quotient_completion`, in `ClusterFan/Completion.lean`, proves it for the complete Ginzburg algebra, and `ClusterFan.Stab_quotient`, in `ClusterFan/CentralCharge.lean`, for the algebra that is not completed. In `cluster-fan-v1.8` Theorem 9.4 of T. Bridgeland and H. Ruddat (arXiv:2505.03433) was a hypothesis. It is now proved for these quivers (`ClusterFan.Cluster_comparison` and `GINZHAT.cluster_comparison_completion`); the credit for this theorem stays with them.

One difference in words stays in Corollary 8.8: Lean has stability conditions with the support property, where the source of the category says "locally finite". For this category the two agree by Section 9.3 of Bridgeland and Ruddat. This agreement is not proved in Lean. The entry of the corollary in `ClusterFan/CORRESPONDENCE.md` has the other points of form.

The new theorems are not in `Challenge.lean`. Corollary 8.8 uses several hundred definitions and instances of this repository, among them the derived category and its stability conditions, so it is not stated from Mathlib alone.

Two AI readers, who saw only Lean statements and their definitions, without the comments, the proofs or the paper, wrote down in words what the new theorems say. One read `SHORTFAN.real_points_all`, the other `GINZHAT.stab_quotient_completion`. Other AI agents compared these accounts with the printed text on 1 January 2027. Proposition 5.7 agrees with the print. Corollary 8.8 agrees with the print, except for the difference in words that is named above ("support property" and "locally finite"). No such reading was made of `ClusterFan.Stab_quotient`, `ClusterFan.Cluster_comparison` and `GINZHAT.cluster_comparison_completion`. No person has made these comparisons.

The proof of Corollary 8.8 is in `Library/Stab/` (60 files). Their comments use short names for its steps, such as `K3`, `S4` and `G5`; `Library/Stab/B94skel.lean` has the statements of these steps.

## Compared statements

| Printed | Lean name | Content |
|---|---|---|
| Theorem A | `DoubledFan.theorem_A` | the doubled cluster fan is a complete simplicial fan with `|W| Cat(W)²` maximal cones; its rays, its faces and its symmetries |
| Theorem B | `DoubledFan.theorem_B` | the sign law for two clusters and an angle below `π/(h+1)`, and the sharp bound |
| Theorem C | `DoubledFan.theorem_C` | the fixed complexes are homotopy Cohen-Macaulay; their dimensions; duality for the reflections |
| not numbered | `DoubledFan.action_exists` | the action of `W` by reflections exists, so the hypothesis `IsAction` of the three theorems can be satisfied |
| not numbered | `DoubledFan.colouring_exists` | the colouring of the diagram exists, so the variable `χ` of the three theorems can be given a value |

## How the statements differ in form from the print

- The complex CPF(W) is defined in Challenge.lean by pairs (b, y) of an almost positive root b and a point y of the orbit W lambda_b. Douvropoulos and Josuat-Vergès define its faces as pairs of a coset of a parabolic subgroup of W and a set f of compatible almost positive roots. The two definitions give the same complex: the pair (g W_f, f) goes to the face {(b, g lambda_b) : b in f}. The Lean theorem ClusterFan.Section_10_1_complexes (Library/Steps/PrintCmp.lean) proves that this is an isomorphism that commutes with W. For rank at least two and the matching choice of the colours, R and S are the maps R and S of Josuat-Vergès; ClusterFan.Remark_5_9_c, Remark_5_9_d and Remark_5_9_f prove this. So Theorem C is about the complexes of his conjecture. These theorems are proved here and are not compared. They use the definitions of the two cited papers as the Lean files write them, and Lean cannot check that these are the definitions of those papers.
- `W` is a finite Coxeter system with a connected diagram, and `V` is the space with the simple roots as basis. The theorems hold for each action `ρ` that satisfies the reflection formula, and for each of the colourings `χ` of the nodes.
- The complexification of `V` is the set of the pairs (real part, imaginary part).
- Theorem B speaks of lists of the elements of two clusters. The numbers `G` and `E` are characterized by their defining property, and the theorem also says that they exist and are unique.
- Theorem C says that permutations `R` and `S` of the vertices exist which act on the rays as the multiplication by `ζ²` and the complex conjugation. By Theorem A there is only one such pair. The printed formulas for `R` and `S_1` on labels and times are not in this statement; they are in the library (Lemma 5.11 in the table).
- In Theorem C, homology and cohomology are defined in `Challenge.lean` from the integral cochains and chains of the complex.
- Two compared proofs differ from the printed ones. Theorem B: Solution.lean uses Library/Steps/Fandet.lean and Library/Steps/Sign1gal.lean, which show that a family of matrices has no kernel along a path, so that the determinant keeps its sign. The printed route is in Library/Steps/PrintPhase.lean, which Solution.lean does not import. Theorem C, for a reflection: all clauses come from the fan in the fixed space, as in the print (Library/Steps/Reflx.lean and Library/Steps/Signextmaps.lean), but two steps differ. Purity and the Cohen-Macaulay property over Z come from a theorem on two complementary subcomplexes of a homology sphere (cm_halves in Library/Steps/Rotcm.lean), and not from a retraction. For the homotopy Cohen-Macaulay property and the homotopy type of the links, the proof first goes to the reflections `S_1` and `S_2` by conjugation with a power of R, and it takes the sum of the two dimensions from a separate theorem (Library/Steps/P4t23.lean), and not from the count of the rays.

## All printed statements

"Compared" says if `lake comparator` checks the statement against `Challenge.lean`. A statement with "no" is proved in the library, but its Lean form is not restated on Mathlib alone. Many of these Lean statements were written for the earlier version of the text and can be more general or differ in form. `-` means that the paper has a definition there and the library has no single Lean name for it.

| Printed | Lean name | Compared |
|---|---|---|
| Theorem A | `DoubledFan.theorem_A` | yes |
| Theorem B | `DoubledFan.theorem_B` | yes |
| Theorem C | `DoubledFan.theorem_C` | yes |
| Example 1.1 | `ClusterFan.Example_8_1_a` `ClusterFan.Example_8_1_b` `ClusterFan.Example_8_1_c` | no |
| Definition 1.2 | `DoubledFan.Linked` | yes (as a definition) |
| Definition 1.3 | `DoubledFan.Fan` | yes (as a definition) |
| Example 1.4 | `SHORTFAN.cone_det_A2` `ClusterFan.Example_8_3` `ClusterFan.Example_8_2_c` | no |
| Lemma 2.1 | `ClusterFan.Lemma_2_1` | no |
| Definition 2.2 | `-` | no |
| Definition 2.3 | `ClusterFan.Lemma_2_4` | no |
| Lemma 2.4 | `ClusterFan.Lemma_2_4` | no |
| Theorem 2.5 | `ClusterFan.Theorem_2_5` | no |
| Lemma 2.6 | `ClusterFan.Lemma_2_6` | no |
| Lemma 2.7 | `ClusterFan.Lemma_3_12_a` `ClusterFan.Lemma_3_12_b` `ClusterFan.Exchange_lemma` `ClusterFan.Lemma_10_1_a` `ClusterFan.Lemma_10_1_b` `ClusterFan.Lemma_10_1_c` `ClusterFan.Lemma_10_1_d` | no |
| Lemma 3.1 | `ClusterFan.Lemma_3_1` | no |
| Lemma 3.2 | `ClusterFan.Lemma_3_2_a` `ClusterFan.Lemma_3_2_b` | no |
| Lemma 3.3 | `ClusterFan.Lemma_3_3` | no |
| Proposition 3.4 | `ClusterFan.Proposition_3_4` | no |
| Lemma 3.5 | `ClusterFan.Lemma_3_5` | no |
| Theorem 3.6 | `ClusterFan.Theorem_3_6_a` `ClusterFan.Theorem_3_6_b` | no |
| Corollary 3.7 | `ClusterFan.Corollary_3_7` | no |
| Lemma 3.8 | `ClusterFan.Lemma_3_8` | no |
| Lemma 3.9 | `ClusterFan.Lemma_3_9` | no |
| Lemma 3.10 | `ClusterFan.Lemma_3_9` | no |
| Proposition 3.11 | `ClusterFan.Proposition_3_10` | no |
| Corollary 3.12 | `ClusterFan.Corollary_3_11_a` `ClusterFan.Corollary_3_11_b` | no |
| Lemma 3.13 | `ClusterFan.Reversal` | no |
| Proposition 3.14 | `ClusterFan.Proposition_3_13` | no |
| Theorem 3.15 | `SHORTFAN.det_window` `ClusterFan.Theorem_3_14` | no |
| Lemma 4.1 | `SHORTFAN.quotient_eig` | no |
| Lemma 4.2 | `ClusterFan.Lemma_4_1_a` `ClusterFan.Lemma_4_1_b` | no |
| Lemma 4.3 | `ClusterFan.Lemma_4_2` | no |
| Lemma 4.4 | `ClusterFan.Lemma_11_9` | no |
| Proposition 4.5 | `ClusterFan.Proposition_4_3_a` `ClusterFan.Proposition_4_3_b` `ClusterFan.Proposition_4_3_c` | no |
| Example 4.6 | `SHORTFAN.example_A3` `SHORTFAN.example_A3_printed` `ClusterFan.Question_8_9_c` | no |
| Definition 4.7 | `ClusterFan.Definition_11_10` `ClusterFan.Cut_spaces_m` | no |
| Lemma 4.8 | `ClusterFan.Lemma_4_6` `ClusterFan.Lemma_4_7_a` `ClusterFan.Lemma_4_7_b` `ClusterFan.Lemma_4_7_c` `ClusterFan.Printed_steps_of_Sections_4_and_5` | no |
| Proposition 4.9 | `ClusterFan.Printed_steps_of_Sections_4_and_5` `ClusterFan.Time_bounds` `ClusterFan.Proposition_11_12` | no |
| Lemma 4.10 | `ClusterFan.Printed_steps_of_Sections_4_and_5` `ClusterFan.Lemma_4_9` `ClusterFan.Lemma_11_13` | no |
| Lemma 4.11 | `ClusterFan.Lemma_4_10` | no |
| Theorem 4.12 | `ClusterFan.Theorem_4_15_a` `ClusterFan.Theorem_4_15_b` `ClusterFan.Theorem_4_15_c` `ClusterFan.Printed_Theorem_4_10` | no |
| Lemma 5.1 | `ClusterFan.Lemma_5_1_a` `ClusterFan.Lemma_5_1_b` | no |
| Lemma 5.2 | `ClusterFan.Lemma_5_2` | no |
| Lemma 5.3 | `ClusterFan.Printed_steps_of_Sections_4_and_5` | no |
| Proposition 5.4 | `ClusterFan.Proposition_5_3` | no |
| Proposition 5.5 | `ClusterFan.Proposition_5_4` | no |
| Proposition 5.6 | `ClusterFan.Proposition_5_5` | no |
| Proposition 5.7 | `SHORTFAN.real_points_all` `SHORTFAN.real_points` `ClusterFan.Real_points_one` `ClusterFan.Printed_Propositions_5_7_to_5_10` | no |
| Lemma 5.8 | `ClusterFan.Lemma_11_24` | no |
| Lemma 5.9 | `ClusterFan.Star_one` `ClusterFan.Lemma_5_6` | no |
| Corollary 5.10 | `ClusterFan.Lemma_5_7` `ClusterFan.Star_one` | no |
| Lemma 5.11 | `ClusterFan.Lemma_5_8_a` `ClusterFan.Lemma_5_8_b` `ClusterFan.Lemma_5_8_c` `ClusterFan.Theorem_B_d` `ClusterFan.Linked_pairs` `ClusterFan.Remark_5_9_h` | no |
| Corollary 5.12 | `ClusterFan.Corollary_5_10` | no |
| Lemma 6.1 | `ClusterFan.Lemma_6_1` | no |
| Proposition 6.2 | `ClusterFan.Proposition_6_2` | no |
| Example 6.3 | `ClusterFan.Example_6_5` | no |
| Lemma 6.4 | `ClusterFan.Lemma_6_6_a` `ClusterFan.Lemma_6_6_b` `ClusterFan.Lemma_6_6_c` | no |
| Proposition 6.5 | `ClusterFan.Theorem_7_1_a` `ClusterFan.Theorem_7_1_b` `ClusterFan.Theorem_D_a` `ClusterFan.Theorem_D_b` `ClusterFan.Solution.Theorem_Main` | no |
| Theorem 6.6 | `ClusterFan.Theorem_6_8` `ClusterFan.Isometries_homotopy` | no |
| Lemma 6.7 | `ClusterFan.Lemma_6_9` | no |
| Corollary 6.8 | `SHORTFAN.spheres_all` `ClusterFan.Corollary_6_4_a` `ClusterFan.Corollary_6_4_b` | no |
| Lemma 7.1 | `ClusterFan.Lemma_11_31` | no |
| Lemma 7.2 | `ClusterFan.Lemma_11_32` | no |
| Section 1, the determinant of the vectors of a maximal cone | `SHORTFAN.cone_det` | no |
| Formula (8.1) | `SHORTFAN.family` `SHORTFAN.family_printed` `SHORTFAN.charpoly_mo` | no |

The library has a level `m`, and the paper prints the case `m = 1`. In the rows of Proposition 4.9 and Lemma 4.10 the clauses on the cones in `ClusterFan.Proposition_11_12` and `ClusterFan.Lemma_11_13` are for `m ≥ 2` only. The printed case is in the other names. `ClusterFan.Printed_steps_of_Sections_4_and_5` is for every `m ≥ 1`: its clause (3) has parts (1) and (3) of Proposition 4.9, and its clause (4) has Lemma 4.10. `ClusterFan.Time_bounds` has part (2) of Proposition 4.9, also for every `m ≥ 1`. `ClusterFan.Lemma_4_9` is Lemma 4.10 for `m = 1`.

Two parts of these statements are not in the Lean theorems. The clause of Example 6.3 on the Springer number of `W`, which the paper quotes from the literature, has no Lean theorem. The decimal values in Example 4.6 are not in the Lean statement; the exact numbers and their comparison are.

The two questions of Section 8 make no claim.

## Licence

The Lean code and the comments inside the `.lean` files are under the Apache License 2.0 (`LICENSE`), the texts are under CC BY 4.0 (`ClusterFan/LICENSE-TEXT.md`).

643 files of `Library/` are, or have parts that are, changed copies of the work of others, under the Apache License 2.0. A comment in each of these files names the source. One file, `Library/Steps/Ncfull/Part1.lean`, is in the first two groups below.

- 567 of the 601 files of `Library/ThirdParty/`, and parts of 34 other files of `Library/`, come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti).
- 34 files of `Library/ThirdParty/`, and parts of 7 other files of `Library/` (`C7rec`, `Ncfull`, `Ncfull/Part1`, `P1hochk`, `P3s91x`, `P3t95h` and `S9top` in `Library/Steps/`), come from the PaperLib library (https://github.com/google-deepmind/formal-papers).
- One proof in each of `Library/Steps/P1l34.lean` and `Library/Steps/Vi97.lean` is a changed copy from Mathlib (https://github.com/leanprover-community/mathlib4).
