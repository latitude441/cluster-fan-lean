# cluster-fan-lean

Lean 4 proofs for two papers by W. J. Cahill:

- *Cluster parking functions and the doubled cluster fan* (the fan paper), <https://doi.org/10.5281/zenodo.25729591>;
- *Convex polytopes and cluster stability spaces from doubled cluster fans* (the geometry paper), <https://doi.org/10.5281/zenodo.25729695>.

Let `W` be a finite irreducible reflection group. The fan paper builds a complete simplicial fan from two copies of the complex of cluster parking functions of `W`, and it proves that the fixed-point complexes of the dihedral symmetries are homotopy Cohen-Macaulay, and so Cohen-Macaulay over the integers. The geometry paper decides for all these groups, and for all Fuss levels, when this fan comes from a convex polytope, and it identifies the cluster stability space of `W` with the regular orbit space, as a complex manifold.

This is the release `cluster-fan-v1.1` of <https://github.com/latitude441/cluster-fan-lean>. The tag fixes all files, the Lean version and the Mathlib commit. It follows `cluster-fan-v1`: it adds 20 files to `Library/` and 13 theorems, and its tables have the statement numbers of the present papers. The other files of `Library/` are the same as in `cluster-fan-v1`.

## What is proved

The two papers have 194 numbered statements (a statement that both papers print counts twice).

| Status | Number |
|---|---|
| Lean theorems cover the statement | 173 |
| Lean theorem with one published theorem as a named hypothesis | 1 |
| Covered in part | 1 |
| **No Lean theorem** | 4 |
| Definitions | 12 |
| Open questions | 3 |

There are 443 Lean theorems. 74 of them do not belong to a numbered statement of the two present papers: `Rank_two_torus` is a further fact on rank two, and the others belong to an earlier version of the text. The last part of `ClusterFan/CORRESPONDENCE.md` lists them. None of the 443 uses `sorry`, and each uses only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The node set `B` and the group `W` are types in the lowest universe (`Type`). This loses nothing: each finite Coxeter group is isomorphic to one with such types.

**Not proved in Lean:**

- **Lemma 8.4 of the fan paper** (in part): m = 1 and Y = V: Lemma_7_4; m >= 2, each flat: Lemma_11_29. For m = 1 and Y not V there is no Lean statement of its own; the equality of the orbit complexes is the library lemma ROTHOM.flat_eq, a step of Theorem 8.1.
- **Lemma 2.30 of the geometry paper**: printed proof only: it has no Lean statement of its own. The printed proof of Theorem 7.2 uses it; the Lean theorem for that result (Theorem_8_6) has its own proof.
- **Lemma B.4 of the geometry paper**: printed proof only: it compares the charts with those of the paper on Milnor fibres.
- **Lemma B.5 of the geometry paper**: printed proof only: it rests on the paper on Milnor fibres.
- **Lemma B.6 of the geometry paper**: printed proof only: it compares the flat functions with those of the paper on Milnor fibres.
- Corollary 8.8 of the geometry paper assumes Theorem 9.4 of T. Bridgeland and H. Ruddat (arXiv:2505.03433), as in the paper. In Lean, `Stab(D)/Br(D)` is a topological space, and its complex structure is any one for which the conclusion of the cited theorem holds. Remark 8.9 cites this corollary.
- The sentences that quote the literature, in Remark 5.15, Question 13.4 and Examples 7.5 and 13.6 of the fan paper and in Remark 8.9 of the geometry paper.

AI systems wrote the formal statements and the formal proofs. Lean checks the proofs. It cannot check that a statement says what the paper says. No person has audited the statements; [`VERIFY.md`](VERIFY.md) shows how you can compare them.

## Where to start

| File | Content |
|---|---|
| [`VERIFY.md`](VERIFY.md) | the verification guide: the main theorems with the exact Lean statements, axioms, hypotheses and commands; the hashes of the files; the limits |
| [`ClusterFan/WhatTheStatementsMean.md`](ClusterFan/WhatTheStatementsMean.md) | the main Lean statements in words, and where a reader can go wrong |
| [`ClusterFan/CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md) | each numbered statement of the two papers: printed text, status, Lean theorems |
| [`VERIFY-FAN.md`](VERIFY-FAN.md), [`VERIFY-GEOMETRY.md`](VERIFY-GEOMETRY.md) | the exact Lean statements for all other numbered statements |
| `VERIFY-DEFINITIONS*.md` | the definitions that the statements use, as Lean prints them |
| `ClusterFan/PAPERS.tsv` | the correspondence as a table |
| `ClusterFan/CLAIMS.tsv` | the Lean names that `check.sh` checks: 219 rows with the numbers of an earlier version of the text, which was one paper, 16 rows (`N1` to `N16`) for wider forms in the present text, and 13 rows (`N17` to `N29`) that are new in this release |
| `ClusterFan/Statements.lean`, `ClusterFan/Separate.lean` | the theorems. `Separate.lean` has those whose files cannot be imported together with the others, because some auxiliary names occur in both |
| `ClusterFan/AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `check.sh`, `replay-seven.sh` | the check, and the kernel replay of seven third-party files |
| `Library/` | the definitions and the proofs, 2,574 files |
| `CITATION.cff` | how to cite this release |

A Lean name such as `ClusterFan.Theorem_7_1_a` has the number of the earlier version. `CORRESPONDENCE.md` and `PAPERS.tsv` give the present number. The names in `Library/` are working names; they have no meaning for the papers. The comments in `Library/` use the numbers of the earlier version, as in `ClusterFan/CLAIMS.tsv`, unless they name one of the two papers. A phrase such as "the earlier paper on shellings" names an earlier paper of the author, and "the source" in some comments is a working text that is not in this repository.

Some comments in `Library/` are old working notes: for example "open goal, not proved here" on a proposition that the file only defines, a remark that a fact was tested on ten groups only, and internal codes. None of the 443 theorems rests on such a note. The axiom lists show no `sorry` and no added axiom, and no statement assumes such a proposition, with one visible exception: `ROTLINKS.UNIT_ROTLINKS` (`Lemma_7_10` and `Theorem_7_16_f`) has two clauses of the form "if ..., then ...". The conclusions of these two clauses are also proved without the condition (`Theorem_7_16_b` and `Theorem_7_16_c`).

## Check the papers

You need Linux, `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names. We ran the scripts on Linux only; on macOS they would need the GNU versions of `sed` and `grep`.

```bash
git clone https://github.com/latitude441/cluster-fan-lean
cd cluster-fan-lean
git checkout cluster-fan-v1.1
lake exe cache get                # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: ClusterFan`. It does three things:

1. It builds the folder `ClusterFan/` and each file of `Library/` that the folder needs.
2. It asks Lean for the axioms of each theorem in `ClusterFan/CLAIMS.tsv`. A `sorry` or an axiom that is not one of the three standard axioms is a failure.
3. It compares the result with the file `ClusterFan/AXIOMS.txt`.

**This release was not built from an empty state, and `lake build` was not run on it.** On 28 December 2026 the script passed on `cluster-fan-v1`, with 430 theorems; that run compiled 1,880 of the 2,556 Lean files and reused the compiled files of an earlier build for the other 676. For this release we compiled only the 20 new files and the two changed files `ClusterFan/Statements.lean` and `ClusterFan/Separate.lean`, with `lean`, against the compiled files of `cluster-fan-v1`. Then steps 2 and 3 of the script passed, with 443 theorems and only the three standard axioms.

It does not compare the statements with the papers. Cost, after the Mathlib cache is in place: a few hours with 8 threads.
Mathlib and its dependencies need 7.4 GB of disk. The Lean toolchain and the download cache of Mathlib come on top of this.

## Kernel replay

`leanchecker`, which is a part of the Lean toolchain, checks the compiled proofs of a module again with the Lean kernel. We ran it one module per call.

- *This release.* It passed on the 22 modules that are new or changed since `cluster-fan-v1`: the 20 new modules of `Library/`, `ClusterFan.Statements` and `ClusterFan.Separate`. It checks the declarations of the module itself and does not check its imports again.
- *The files of `cluster-fan-v1`.* Before the last change of these files, which was in comments only, it passed on 2,549 of the 2,556 modules. After the last run of `check.sh` for that release we ran it on 134 of the 1,880 modules that this run compiled again. It passed on all 134. So the compiled files of 803 modules of that release have passed: these 134, and 669 that passed before and were not compiled again. For the other 1,746 modules that were compiled again, only the compiled files from before the change of comments have passed.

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

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text (this file, the guides, the tables and the comments) has the Creative Commons Attribution 4.0 International
licence (`LICENSE-TEXT.md`). The files in `Library/ThirdParty/`, and parts of some other files of `Library/`, are changed copies from the Tau Ceti project
(https://github.com/TauCetiProject/TauCeti) and from PaperLib (https://github.com/google-deepmind/formal-papers), both under the Apache License 2.0. Each file of `Library/ThirdParty/` names
its source and keeps the copyright notice. In comments of these files `[file]` stands for a file path that is left out.
