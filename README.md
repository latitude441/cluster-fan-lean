# Lean proofs for "A complete simplicial fan from pairs of clusters"

Lean 4 proofs of the theorems of the paper *A complete simplicial fan from pairs of clusters* by W. J. Cahill. This is the release `cluster-fan-v1.8` of https://github.com/latitude441/cluster-fan-lean.

- `Challenge.lean` states the three main theorems. Its only import is Mathlib, and it defines each object of the statements. Read this file to judge what is claimed.
- `Solution.lean` proves the same statements, under the same names.
- `ShortFan/` has the bridge from these definitions to the library (`Bridge.lean`) and the statements that are new in this paper.
- `ClusterFan/` and `Library/` are the library. They were written for an earlier, longer draft of the paper, *Cluster parking functions and the doubled cluster fan*, which is unpublished. Names such as `ClusterFan.Lemma_3_12_a`, and the table `ClusterFan/CLAIMS.tsv`, have the numbers of a still earlier version; `ClusterFan/CORRESPONDENCE.md` and `ClusterFan/PAPERS.tsv` have those of the longer draft. In `ClusterFan/`, Theorem B is Theorem A of the present paper, and Theorem A is Theorem B. The table below has the numbers of the present paper. Where the pages in `ClusterFan/` name `check.sh`, `VERIFY.md` or another page that begins with `VERIFY`, they mean files of the release for the longer version, not the files of this release.
- `ClusterFan/PROOF-ROUTES.tsv` says for each theorem, lemma, proposition, corollary and example of the paper if the Lean proof follows the printed one, and names the step that differs. Its first column has the numbers of the present paper; all other numbers in it are those of the longer draft. An AI system made this table from the proofs of the longer draft and added the rows that are new. Several proofs are printed in a shorter form in the present paper, and nobody has compared these forms with the Lean proofs.

**Who wrote it.** AI systems (chiefly Claude of Anthropic, and GPT models of OpenAI used through Codex, with some use of Gemini and Grok in the same project) wrote the Lean statements and proofs, under the direction of the author. **No person has compared the formal statements with the printed text.** An AI reader who saw neither the paper nor the proofs wrote down in words what the five statements of `Challenge.lean` say. A second AI agent compared this with the printed paper on 31 December 2026 and reported that Theorems A, B and C agree with the print in each clause. For most of the other statements no such comparison was made; `ClusterFan/READERS.md` has the readings that were made for the longer draft.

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

No statement and no proof idea is new; the definitions and the five compared statements are, symbol for symbol, those of `cluster-fan-v1.7`. The comments of `Challenge.lean` now state each theorem in words and say where the question comes from: Theorem C proves, for every finite irreducible reflection group, a conjecture that Josuat-Vergès made for the symmetric groups (arXiv:2607.04999, Section 8.1). In the other files we deleted left-over search and print commands and old compatibility switches, we replaced two deprecated lemma names in the proofs of one file, and we corrected comments. The licence of the texts moved to `ClusterFan/LICENSE-TEXT.md`.

## Compared statements

| Printed | Lean name | Content |
|---|---|---|
| Theorem A | `DoubledFan.theorem_A` | the doubled cluster fan is a complete simplicial fan with `|W| Cat(W)²` maximal cones; its rays, its faces and its symmetries |
| Theorem B | `DoubledFan.theorem_B` | the sign law for two clusters and an angle below `π/(h+1)`, and the sharp bound |
| Theorem C | `DoubledFan.theorem_C` | the fixed complexes are homotopy Cohen-Macaulay; their dimensions; duality for the reflections |
| not numbered | `DoubledFan.action_exists` | the action of `W` by reflections exists, so the hypothesis `IsAction` of the three theorems can be satisfied |
| not numbered | `DoubledFan.colouring_exists` | the colouring of the diagram exists, so the variable `χ` of the three theorems can be given a value |

## How the statements differ in form from the print

- `W` is a finite Coxeter system with a connected diagram, and `V` is the space with the simple roots as basis. The theorems hold for each action `ρ` that satisfies the reflection formula, and for each of the colourings `χ` of the nodes.
- The complexification of `V` is the set of the pairs (real part, imaginary part).
- Theorem B speaks of lists of the elements of two clusters. The numbers `G` and `E` are characterized by their defining property, and the theorem also says that they exist and are unique.
- Theorem C says that permutations `R` and `S` of the vertices exist which act on the rays as the multiplication by `ζ²` and the complex conjugation. By Theorem A there is only one such pair. The printed formulas for `R` and `S_1` on labels and times are not in this statement; they are in the library (Lemma 5.11 in the table).
- In Theorem C, homology and cohomology are defined in `Challenge.lean` from the integral cochains and chains of the complex.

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
| Proposition 4.9 | `ClusterFan.Proposition_11_12` | no |
| Lemma 4.10 | `ClusterFan.Lemma_11_13` | no |
| Lemma 4.11 | `ClusterFan.Lemma_4_10` | no |
| Theorem 4.12 | `ClusterFan.Theorem_4_15_a` `ClusterFan.Theorem_4_15_b` `ClusterFan.Theorem_4_15_c` `ClusterFan.Printed_Theorem_4_10` | no |
| Lemma 5.1 | `ClusterFan.Lemma_5_1_a` `ClusterFan.Lemma_5_1_b` | no |
| Lemma 5.2 | `ClusterFan.Lemma_5_2` | no |
| Lemma 5.3 | `ClusterFan.Printed_steps_of_Sections_4_and_5` | no |
| Proposition 5.4 | `ClusterFan.Proposition_5_3` | no |
| Proposition 5.5 | `ClusterFan.Proposition_5_4` | no |
| Proposition 5.6 | `ClusterFan.Proposition_5_5` | no |
| Proposition 5.7 | `SHORTFAN.real_points` `ClusterFan.Real_points_one` `ClusterFan.Printed_Propositions_5_7_to_5_10` | no |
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

Three parts of these statements are not in the Lean theorems, or only in a special form. The clause of Example 6.3 on the Springer number of `W`, which the paper quotes from the literature, has no Lean theorem. The decimal values in Example 4.6 are not in the Lean statement; the exact numbers and their comparison are. The last sentence of Proposition 5.7 is proved for linked pairs whose first facet is `[C,1]_0`; the general case follows by translation with `W`.

The two questions of Section 8 make no claim.

## Licence

The Lean code is under the Apache License 2.0 (`LICENSE`), the texts are under CC BY 4.0 (`ClusterFan/LICENSE-TEXT.md`).

643 files of `Library/` are, or have parts that are, changed copies of the work of others, under the Apache License 2.0. A comment in each of these files names the source. One file, `Library/Steps/Ncfull/Part1.lean`, is in the first two groups below.

- 567 of the 601 files of `Library/ThirdParty/`, and parts of 34 other files of `Library/`, come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti).
- 34 files of `Library/ThirdParty/`, and parts of 7 other files of `Library/` (`C7rec`, `Ncfull`, `Ncfull/Part1`, `P1hochk`, `P3s91x`, `P3t95h` and `S9top` in `Library/Steps/`), come from the PaperLib library (https://github.com/google-deepmind/formal-papers).
- One proof in each of `Library/Steps/P1l34.lean` and `Library/Steps/Vi97.lean` is a changed copy from Mathlib (https://github.com/leanprover-community/mathlib4).
