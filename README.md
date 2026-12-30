# cluster-fan-lean

Lean 4 proofs for two papers by W. J. Cahill:

- *Cluster parking functions and the doubled cluster fan* (the fan paper), <https://doi.org/10.5281/zenodo.25729591>;
- *Convex polytopes and cluster stability spaces from doubled cluster fans* (the geometry paper), <https://doi.org/10.5281/zenodo.25729695>.

Let `W` be a finite irreducible reflection group. The fan paper builds a complete simplicial fan from two copies of the complex of cluster parking functions of `W`, and it proves that the fixed-point complexes of the dihedral symmetries are homotopy Cohen-Macaulay, and so Cohen-Macaulay over the integers. The geometry paper decides for all these groups, and for all Fuss levels, when this fan comes from a convex polytope, and it identifies the cluster stability space of `W` with the regular orbit space, as a complex manifold.

This is the release `cluster-fan-v1.5` of <https://github.com/latitude441/cluster-fan-lean>. "Release" means a git tag: it fixes all files, the Lean version and the Mathlib commit. It follows `cluster-fan-v1.4`. New are 17 theorems:

- seven in `ClusterFan/Separate.lean` for the fan paper. Six of them have formal proofs with the steps of the printed proofs: Theorem A, Theorem B (1), Theorems 4.10 and 4.11, Propositions 5.7 to 5.10, and the steps of Sections 4 and 5 that had a formal theorem only for `m >= 2`. The seventh compares the complexes with those of T. Douvropoulos and M. Josuat-Vergès, for each `m` (Section 10.1);
- eight in `ClusterFan/PrintedProofs.lean` for the geometry paper: Lemmas B.4, B.5 and B.6, which had no Lean theorem, Lemma 8.3 with its printed clauses only, and a second proof of Theorem 8.7, which has the steps of the printed proof and assumes one published proposition, as the print does;
- two in `ClusterFan/Separate.lean` for the fact (C1) of the geometry paper, with its printed proof.

New are also:

- `ClusterFan/PresentNumbers.lean` and the end of `ClusterFan/Separate.lean`: a second name for each theorem of the list, with its number in the present papers;
- 11 changed rows of `ClusterFan/PROOF-ROUTES.tsv`, for the new proofs;
- `compare-new.sh` and the folder `compare/`: the comparison of the 17 new theorems with their statements. The word `sorry` in `compare/` stands in the place of the proofs, on purpose.

`Library/` has 19 new files, and no other file of it changed. The eight main theorems (`ClusterFan/Challenge.lean`, `ClusterFan/Solution.lean`) and the script `check.sh` are the same.

**The two papers are not published yet.** Their DOIs are reserved, and `doi.org` answers "not found" until the papers appear. Until then you can compare the Lean statements with the printed text only as `ClusterFan/CORRESPONDENCE.md` quotes it.

## What is proved

The two papers have 196 numbered statements (a statement that both papers print counts twice).

| Status | Number |
|---|---|
| Lean theorems cover the statement | 180 |
| Lean theorem with one published theorem as a named hypothesis | 1 |
| No Lean theorem | 0 |
| Definitions | 12 |
| Open questions | 3 |

There are 494 Lean theorems. 85 of them do not belong to a numbered statement of the two present papers: 9 are for the facts (C1), (C2) and (C3), which have no number; `Section_10_1_complexes` is for Section 10.1 of the fan paper; `Rank_two_torus` is a further fact on rank two; `Colouring_exists` says that a colouring exists; and the other 73 belong to an earlier version of the text. `ClusterFan/CORRESPONDENCE.md` lists the 9 before Proposition 5.1 of the geometry paper, `Section_10_1_complexes` before Theorem 11.1 of the fan paper, and the others in its last part. None of the 494 uses `sorry`, and each uses only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The node set `B` and the group `W` are types in the lowest universe (`Type`). This loses nothing: each finite Coxeter group is isomorphic to one with such types.

**Not proved in Lean, or proved with a condition:**

- **Unnumbered text of the fan paper.** Section 10.1 of the fan paper compares the complexes and the maps with earlier definitions. For each `m` the theorem `Section_10_1_complexes` compares the complex with that of Douvropoulos and Josuat-Vergès. For `m = 1` Lean has the comparison with the complex and the maps `R`, `S` and `SR` of Josuat-Vergès: `Remark_5_9_c`, `Remark_5_9_d` and `Remark_5_9_f`, in the entry of Remark 5.15. These theorems use the definitions of the two cited papers as the Lean files write them (`Library/Steps/PrintCmp.lean`, and `P1B.cpfJV`, `P4R61.rJV`, `P1C.sJV`, `P1C.srJV`). Lean cannot check that they are the definitions of those papers. All other Lean statements are about the complexes and the maps as the fan paper defines them.
- **The printed proof of Theorem 8.7 of the geometry paper** uses Proposition A.13 of W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups* (doi 10.5281/zenodo.25704630). `Complex_structure_printed` has the steps of this proof, with the used clauses as a named hypothesis. The repository of that paper has a formal proof of the proposition; the two repositories cannot be imported together, because they declare the same auxiliary names in different files. `Theorem_10_9_b` has the same conclusion, another proof and no such hypothesis.
- Corollary 8.8 of the geometry paper assumes Theorem 9.4 of T. Bridgeland and H. Ruddat (arXiv:2505.03433), as in the paper. In Lean, `Stab(D)/Br(D)` is a topological space, and its complex structure is any one for which the conclusion of the cited theorem holds. Remark 8.9 cites this corollary.
- The sentences that quote the literature, in Remark 5.15, Question 13.4 and Examples 7.5 and 13.6 of the fan paper and in Remark 8.9 of the geometry paper.

AI systems wrote the formal statements and the formal proofs. Lean checks the proofs. It cannot check that a statement says what the paper says. Two AI readers, of two model families, compared the statements of the eight main theorems with the printed ones, without the names and the proofs, and found that each says what the paper prints ([`ClusterFan/READERS.md`](ClusterFan/READERS.md)). One AI reader compared the 17 theorems that are new in this release with the printed text, and accepted each of them; it also found the 10 altered statements that were hidden among the items ([`ClusterFan/READERS.md`](ClusterFan/READERS.md), last section). No person has audited the statements; [`VERIFY.md`](VERIFY.md) shows how you can compare them.

## Where to start

| File | Content |
|---|---|
| [`VERIFY.md`](VERIFY.md) | the verification guide: the main theorems with the exact Lean statements, axioms, hypotheses and commands; the hashes of the files; the limits |
| [`ClusterFan/Challenge.lean`](ClusterFan/Challenge.lean) | the eight main theorems, each as one Lean statement, with the points of form that a reader must accept |
| [`ClusterFan/READERS.md`](ClusterFan/READERS.md) | the reports of the two AI readers of these eight statements, clause by clause, and the reading of the 17 theorems that are new in this release |
| [`ClusterFan/WhatTheStatementsMean.md`](ClusterFan/WhatTheStatementsMean.md) | the main Lean statements in words, and where a reader can go wrong |
| [`ClusterFan/CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md) | each numbered statement of the two papers: printed text, status, Lean theorems |
| [`VERIFY-FAN.md`](VERIFY-FAN.md), [`VERIFY-GEOMETRY.md`](VERIFY-GEOMETRY.md) | the exact Lean statements for all other numbered statements |
| `VERIFY-DEFINITIONS*.md` | the definitions that the statements use, as Lean prints them |
| `ClusterFan/PAPERS.tsv` | the correspondence as a table |
| `ClusterFan/PROOF-ROUTES.tsv` | for each numbered statement: does the formal proof follow the printed one |
| `ClusterFan/CLAIMS.tsv` | the Lean names that `check.sh` checks: 219 rows with the numbers of an earlier version of the text, which was one paper, 16 rows (`N1` to `N16`) for wider forms in the present text, 13 rows (`N17` to `N29`) that were new in `cluster-fan-v1.1`, 14 rows (`N30` to `N43`) that were new in `cluster-fan-v1.2`, 11 rows (`N44` to `N54`) that were new in `cluster-fan-v1.3`, 8 rows (`N55` to `N62`) that were new in `cluster-fan-v1.4`, and 10 rows (`N63` to `N72`) that are new in this release. The rows `N60` to `N62`, for Lemmas B.4 to B.6 of the geometry paper, had no Lean theorem before this release |
| `ClusterFan/Solution.lean`, `ClusterFan/MainTheorems/` | the eight main theorems and their proofs from the other theorems; examples for the definitions; the proof that the hypotheses can hold |
| `ClusterFan/PrintedProofs.lean` | Lemmas 8.3, B.4, B.5 and B.6 of the geometry paper, and the second proof of its Theorem 8.7 |
| `ClusterFan/PresentNumbers.lean` | the second names, with the present numbers, for the theorems of `Statements.lean` and `PrintedProofs.lean`; those for `Separate.lean` and `Solution.lean` are at the end of `Separate.lean` |
| `ClusterFan/Statements.lean`, `ClusterFan/Separate.lean` | the other theorems. `Separate.lean` has those whose files cannot be imported together with the others, because some auxiliary names occur in both. `Solution.lean` belongs to the group of `Separate.lean` |
| `ClusterFan/AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `check.sh`, `compare.sh`, `compare-new.sh`, `replay-seven.sh` | the check, the comparison of the eight main theorems with `Challenge.lean`, the comparison of the 17 new theorems with the statements in `compare/`, and the kernel replay of seven third-party files |
| `compare/` | the statements of the 17 new theorems, without proofs |
| `Library/` | the definitions and the proofs, 2,607 files |
| `CITATION.cff` | how to cite this release |

**Names and numbers.** The names in the namespaces `FanPaper` and `GeometryPaper` have the present numbers, as in `GeometryPaper.Theorem_8_7_part2`. Do not search for a printed number in the other names. A name such as `ClusterFan.Theorem_7_1_a` has the number of the earlier version: `Theorem_8_6` is Theorem 7.2 of the geometry paper, and `Lemma_11_19` is its Lemma 2.12 for `m >= 2`. `CORRESPONDENCE.md` and `PAPERS.tsv` give the present number. The names in `Library/` are working names; they have no meaning for the papers. The comments in `Library/` use the numbers of the earlier version, as in `ClusterFan/CLAIMS.tsv`, unless they name one of the two papers. A phrase such as "the earlier paper on shellings" names an earlier paper of the author, and "the source" in some comments is a working text that is not in this repository.

Some comments in `Library/` are old working notes: for example "open goal, not proved here" on a proposition that the file only defines, a remark that a fact was tested on ten groups only, and internal codes. None of the 494 theorems rests on such a note. The axiom lists show no `sorry` and no added axiom, and no statement assumes such a proposition, with one visible exception: `ROTLINKS.UNIT_ROTLINKS` (`Lemma_7_10` and `Theorem_7_16_f`) has two clauses of the form "if ..., then ...". The conclusions of these two clauses are also proved without the condition (`Theorem_7_16_b` and `Theorem_7_16_c`).

## Check the papers

You need Linux, `git`, `curl` and `bash`. We ran the scripts on Linux only; on macOS they would need the GNU versions of `sed` and `grep`.

**Before you start: what the check needs.** These are the figures of the build of `cluster-fan-v1.1` from an empty state, with 8 threads on 8 fixed cores of a shared server (AMD EPYC 9655P). The figures do not include the 7 files that were new in `cluster-fan-v1.2`, the 7 files that were new in `cluster-fan-v1.3`, the 14 files that were new in `cluster-fan-v1.4` and the 21 files that are new in this release.

| What | Figure |
|---|---|
| Memory | **about 42 GB for one file.** One Lean process, for `Library/Steps/Rem3.lean`, reached 42.5 GB of resident memory, which includes the Mathlib files that it maps. We measured the memory only in the last 12 minutes of the build; the largest other process there reached 10.3 GB. We recommend a machine with 64 GB |
| Time | 1 hour 38 minutes for `check.sh` after the Mathlib cache was in place; the sum over all files is 9.6 hours. The slowest files are `Library/Steps/Rem3.lean` and `Library/Steps/P6h34t.lean`, with 23 minutes each. The first of them runs almost alone at the end, so more threads help little there |
| Disk | keep 30 GB free: Mathlib and its packages 7.8 GB, the Lean toolchain 3.2 GB, the download cache about 0.5 GB, and the build folder about 13 GB. The last figure is an estimate: 5.3 GB were measured, without the files `*.setup.json` (up to 6.6 MB for each module), which our run emptied to save disk |

`LEAN_NUM_THREADS=2 bash check.sh` uses two threads. It lowers the sum of the memory, but not the 42 GB of the one file. With less memory you can build a part: `lake build ClusterFan.Separate` does not need that file, and it has the eight main theorems of `ClusterFan/Solution.lean`. One file of the library with all that it imports is `lake build Library.Steps.Onemapone`, for example (Lemma 8.4 of the fan paper for `m = 1`). Such a part is not the full check.

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y     # elan, the installer of Lean; without -y it asks questions
. "$HOME/.elan/env"                                                 # puts lake and lean on the PATH of this shell
git clone https://github.com/latitude441/cluster-fan-lean
cd cluster-fan-lean
git checkout cluster-fan-v1.5
# compare these ten lines with Section 4 of VERIFY.md, before you build
for f in check.sh compare.sh compare-new.sh replay-seven.sh lakefile.toml lake-manifest.json lean-toolchain Library ClusterFan compare; do echo "$(git rev-parse "cluster-fan-v1.5:$f")  $f"; done
lake exe cache get                                                  # compiled Mathlib, for the commit in lake-manifest.json
LEAN_NUM_THREADS=8 bash check.sh                                    # 8 threads; without this variable Lean uses all cores
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: ClusterFan`. It does three things:

1. It builds the folder `ClusterFan/` and each file of `Library/` that the folder needs.
2. It asks Lean for the axioms of each theorem in `ClusterFan/CLAIMS.tsv`. A `sorry` or an axiom that is not one of the three standard axioms is a failure.
3. It compares the result with the file `ClusterFan/AXIOMS.txt`.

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

**`cluster-fan-v1.3` was built on top of that build.** On 29 December 2026 we ran `check.sh` in the same folder on the files of that release. Lean compiled the 7 new files of `Library/Uniform/` and `ClusterFan/Separate.lean`; the other 2,582 files are the same as in `cluster-fan-v1.2` and were not compiled again. The script ended with exit code 0: 468 theorems, only the three standard axioms, `CHECK PASS: ClusterFan`.

**`cluster-fan-v1.3` was also built from an empty state.** On 29 December 2026 `check.sh` ran on the files of that tag on another machine, with 8 threads and with no compiled file of `Library/` or `ClusterFan/` at the start. It ended after 1 hour 30 minutes with exit code 0, 468 theorems and `CHECK PASS: ClusterFan`. The largest process reached 42.5 GB, as before.

**`cluster-fan-v1.4` was built on top of these two builds of `cluster-fan-v1.3`, one on each machine, and not again from an empty state.** On 29 December 2026 we put the compiled files of `cluster-fan-v1.3` into a folder with the files of that release, built it there and ran `check.sh`. Lean compiled 54 files: the 14 new files, `ClusterFan/Statements.lean` and `ClusterFan/Separate.lean`, the three files of `Library/` with changed comments, and the 35 files of `Library/` that import them. The other 2,550 files are the same as in `cluster-fan-v1.3` and were not compiled again. On both machines the script ended with exit code 0: 477 theorems, only the three standard axioms, `CHECK PASS: ClusterFan`.

**`cluster-fan-v1.5` was built on top of the build of `cluster-fan-v1.4` on the second machine, and not again from an empty state.** On 29 December 2026 we put the compiled files of `cluster-fan-v1.4` into a folder with the files of this release, built it there and ran `check.sh`. Lean compiled 22 files: the 19 new files of `Library/`, the new files `ClusterFan/PrintedProofs.lean` and `ClusterFan/PresentNumbers.lean`, and `ClusterFan/Separate.lean`. The other 2,603 files are the same as in `cluster-fan-v1.4` and were not compiled again. The script ended with exit code 0: 494 theorems, only the three standard axioms, `CHECK PASS: ClusterFan`.

The script does not compare the statements with the papers. While step 1 runs, the script prints nothing more; `tail -f .lake/build-ClusterFan.log` in a second terminal shows the progress. The count in this log includes the jobs of Mathlib, so it starts high. The many warnings "imports ... which is designed for use with the module system" are expected.

**Comparison of the statements with the proofs.** `ClusterFan/Challenge.lean` states the eight main theorems, each as one proposition, and `ClusterFan/Solution.lean` proves them. On 29 December 2026 we ran `bash compare.sh` on the Lean files of `cluster-fan-v1.4`; the eight statements, their proofs and all files that they use are the same in this release. The script writes the eight statements of `Challenge.lean` without their proofs into a file and runs `lake comparator`, which is a part of the Lean toolchain. This program compares the eight theorems with the statements of `Challenge.lean`, looks for other axioms, and gives the proofs, with all that they use, to further checkers. All eight statements agree, and the only axioms are the three standard ones. These checkers accepted the proofs with all that they use, 141,238 declarations in the count of `lean4lean`: the Lean kernel in its paranoid mode, `lean4lean`, `nanoda`, `con-leche`, `con-ron` and the default Lean kernel. As a test we gave the program the negation of Theorem A of the fan paper in the place of the statement, with the proof of `Solution.lean`; it refused. We ran the script two times, on two machines. On the first one we used the option `--inadvisably-no-sandbox`, because it did not have the program `bwrap`; the comparator prints for this case that the run is "not trustworthy". On the second one the sandbox was on. That machine does not let `bwrap` make a new `/proc`, so we started `bwrap` through a small script (the variable `COMPARATOR_BWRAP`) which gives it a private `/proc`, readable only; all other options were those of Lean. Both runs had the same result. To repeat it: `bash compare.sh` without an option starts `bwrap` (package `bubblewrap`), which needs unprivileged user namespaces. In most containers `bwrap` stops with "Creating new namespace failed: Operation not permitted"; then use a machine or a virtual machine that allows them, or `bash compare.sh --inadvisably-no-sandbox`.

**The statements that are new in this release.** The files `compare/NewStatementsSeparate.lean` and `compare/NewStatements.lean` state the 17 new theorems without proofs, 9 and 8 of them. They are in two groups, because the proof files of the two groups cannot be imported together. On 29 December 2026 we ran both groups of `compare-new.sh` on the Lean files of this release, at the same time, with the sandbox on and with the small script for `/proc` that is named above. All 17 statements agree with the proved theorems, and the only axioms are the three standard ones. The same six checkers accepted the proofs with all that they use: 59,864 declarations for the first group and 100,121 for the second one, in the count of `lean4lean`. As a test we gave the program three wrong statements with the true proofs, and it refused each of them: Fact (C1) with the two maximal cones exchanged in the hypothesis, the negation of `Printed_Theorem_B_1`, and `Mirror_lemma` with "in the space" in the place of "not in the space". To repeat the comparison: `bash compare-new.sh`.

`Challenge.lean` and the files of `compare/` use the definitions of `Library/`. They do not state the theorems from Mathlib alone. So the comparison shows that the proofs prove these statements, and you must still read the definitions.

## Kernel replay

`leanchecker`, which is a part of the Lean toolchain, checks the compiled proofs of a module again with the Lean kernel. We ran it one module per call.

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

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text (this file, the guides, the tables and the comments) has the Creative Commons Attribution 4.0 International
licence (`LICENSE-TEXT.md`). The files in `Library/ThirdParty/`, and parts of some other files of `Library/`, are changed copies from the Tau Ceti project
(https://github.com/TauCetiProject/TauCeti) and from PaperLib (https://github.com/google-deepmind/formal-papers), both under the Apache License 2.0. Each file of `Library/ThirdParty/` names
its source and keeps the copyright notice. In comments of these files `[file]` stands for a file path that is left out.
