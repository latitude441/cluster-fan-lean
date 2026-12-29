# cluster-fan-lean

Lean 4 proofs for two papers by W. J. Cahill:

- *Cluster parking functions and the doubled cluster fan* (the fan paper), <https://doi.org/10.5281/zenodo.25729591>;
- *Convex polytopes and cluster stability spaces from doubled cluster fans* (the geometry paper), <https://doi.org/10.5281/zenodo.25729695>.

Let `W` be a finite irreducible reflection group. The fan paper builds a complete simplicial fan from two copies of the complex of cluster parking functions of `W`, and it proves that the fixed-point complexes of the dihedral symmetries are homotopy Cohen-Macaulay, and so Cohen-Macaulay over the integers. The geometry paper decides for all these groups, and for all Fuss levels, when this fan comes from a convex polytope, and it identifies the cluster stability space of `W` with the regular orbit space, as a complex manifold.

This is the release `cluster-fan-v1.3` of <https://github.com/latitude441/cluster-fan-lean>. "Release" means a git tag: it fixes all files, the Lean version and the Mathlib commit. It follows `cluster-fan-v1.2`: it adds the 7 files of `Library/Uniform/` and 11 theorems. Two of them are for statements that are new in the geometry paper: Lemma 5.4 (`Distance_test`) and Lemma 6.4 (`Small_diagrams`). The other nine are further theorems for Theorem A, Theorems 4.1, 5.3 and 6.2 and Propositions 4.10 and 6.3 of that paper, with proofs that use no list of types; eight of them are for rank at least 3, and `Uniform_A3` is for the type `A_3`. No other file of `Library/` changed, and `check.sh` is the same.

**The two papers are not published yet.** Their DOIs are reserved, and `doi.org` answers "not found" until the papers appear. Until then you can compare the Lean statements with the printed text only as `ClusterFan/CORRESPONDENCE.md` quotes it.

## What is proved

The two papers have 196 numbered statements (a statement that both papers print counts twice).

| Status | Number |
|---|---|
| Lean theorems cover the statement | 177 |
| Lean theorem with one published theorem as a named hypothesis | 1 |
| **No Lean theorem** | 3 |
| Definitions | 12 |
| Open questions | 3 |

There are 468 Lean theorems. 81 of them do not belong to a numbered statement of the two present papers: 7 are for the facts (C1), (C2) and (C3), which have no number; `Rank_two_torus` is a further fact on rank two; and the other 73 belong to an earlier version of the text. `ClusterFan/CORRESPONDENCE.md` lists the 7 before Proposition 5.1 of the geometry paper and the others in its last part. None of the 468 uses `sorry`, and each uses only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The node set `B` and the group `W` are types in the lowest universe (`Type`). This loses nothing: each finite Coxeter group is isomorphic to one with such types.

**Not proved in Lean:**

- **Lemma B.4 of the geometry paper**: printed proof only: it compares the charts with those of the paper on Milnor fibres.
- **Lemma B.5 of the geometry paper**: printed proof only: it rests on the paper on Milnor fibres.
- **Lemma B.6 of the geometry paper**: printed proof only: it compares the flat functions with those of the paper on Milnor fibres.
- **Unnumbered text of the fan paper.** A part of the comparison with earlier definitions, in Section 10.1 of the fan paper. For `m = 1` Lean has the comparison with the complex and the maps `R`, `S` and `SR` of Josuat-Vergès: `Remark_5_9_c`, `Remark_5_9_d` and `Remark_5_9_f`, in the entry of Remark 5.15. These theorems use his definitions as the Lean files write them (`P1B.cpfJV`, `P4R61.rJV`, `P1C.sJV`, `P1C.srJV`). Lean cannot check that they are the definitions of his paper. The comparison with the complexes of Douvropoulos, for each `m`, is not a statement of any of the 468 theorems; for it, read the printed proof. All other Lean statements are about the complexes and the maps as the fan paper defines them.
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
| `ClusterFan/CLAIMS.tsv` | the Lean names that `check.sh` checks: 219 rows with the numbers of an earlier version of the text, which was one paper, 16 rows (`N1` to `N16`) for wider forms in the present text, 13 rows (`N17` to `N29`) that were new in `cluster-fan-v1.1`, 14 rows (`N30` to `N43`) that were new in `cluster-fan-v1.2`, and 11 rows (`N44` to `N54`) that are new in this release |
| `ClusterFan/Statements.lean`, `ClusterFan/Separate.lean` | the theorems. `Separate.lean` has those whose files cannot be imported together with the others, because some auxiliary names occur in both |
| `ClusterFan/AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `check.sh`, `replay-seven.sh` | the check, and the kernel replay of seven third-party files |
| `Library/` | the definitions and the proofs, 2,588 files |
| `CITATION.cff` | how to cite this release |

**Do not search for a printed number in the Lean names.** A name such as `ClusterFan.Theorem_7_1_a` has the number of the earlier version: `Theorem_8_6` is Theorem 7.2 of the geometry paper, and `Lemma_11_19` is its Lemma 2.12 for `m >= 2`. `CORRESPONDENCE.md` and `PAPERS.tsv` give the present number. The names in `Library/` are working names; they have no meaning for the papers. The comments in `Library/` use the numbers of the earlier version, as in `ClusterFan/CLAIMS.tsv`, unless they name one of the two papers. A phrase such as "the earlier paper on shellings" names an earlier paper of the author, and "the source" in some comments is a working text that is not in this repository.

Some comments in `Library/` are old working notes: for example "open goal, not proved here" on a proposition that the file only defines, a remark that a fact was tested on ten groups only, and internal codes. None of the 468 theorems rests on such a note. The axiom lists show no `sorry` and no added axiom, and no statement assumes such a proposition, with one visible exception: `ROTLINKS.UNIT_ROTLINKS` (`Lemma_7_10` and `Theorem_7_16_f`) has two clauses of the form "if ..., then ...". The conclusions of these two clauses are also proved without the condition (`Theorem_7_16_b` and `Theorem_7_16_c`).

## Check the papers

You need Linux, `git`, `curl` and `bash`. We ran the scripts on Linux only; on macOS they would need the GNU versions of `sed` and `grep`.

**Before you start: what the check needs.** These are the figures of the build of `cluster-fan-v1.1` from an empty state, with 8 threads on 8 fixed cores of a shared server (AMD EPYC 9655P). The figures do not include the 7 files that were new in `cluster-fan-v1.2` and the 7 files that are new in this release.

| What | Figure |
|---|---|
| Memory | **about 42 GB for one file.** One Lean process, for `Library/Steps/Rem3.lean`, reached 42.5 GB of resident memory, which includes the Mathlib files that it maps. We measured the memory only in the last 12 minutes of the build; the largest other process there reached 10.3 GB. We recommend a machine with 64 GB |
| Time | 1 hour 38 minutes for `check.sh` after the Mathlib cache was in place; the sum over all files is 9.6 hours. The slowest files are `Library/Steps/Rem3.lean` and `Library/Steps/P6h34t.lean`, with 23 minutes each. The first of them runs almost alone at the end, so more threads help little there |
| Disk | keep 30 GB free: Mathlib and its packages 7.8 GB, the Lean toolchain 3.2 GB, the download cache about 0.5 GB, and the build folder about 13 GB. The last figure is an estimate: 5.3 GB were measured, without the files `*.setup.json` (up to 6.6 MB for each module), which our run emptied to save disk |

`LEAN_NUM_THREADS=2 bash check.sh` uses two threads. It lowers the sum of the memory, but not the 42 GB of the one file. With less memory you can build a part: `lake build ClusterFan.Separate` does not need that file, and it has the classification of the polytopal fans (Theorem A of the geometry paper). One file of the library with all that it imports is `lake build Library.Steps.Onemapone`, for example (Lemma 8.4 of the fan paper for `m = 1`). Such a part is not the full check.

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y     # elan, the installer of Lean; without -y it asks questions
. "$HOME/.elan/env"                                                 # puts lake and lean on the PATH of this shell
git clone https://github.com/latitude441/cluster-fan-lean
cd cluster-fan-lean
git checkout cluster-fan-v1.3
# compare these seven lines with Section 4 of VERIFY.md, before you build
for f in check.sh replay-seven.sh lakefile.toml lake-manifest.json lean-toolchain Library ClusterFan; do echo "$(git rev-parse "cluster-fan-v1.3:$f")  $f"; done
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

**This release was built on top of that build, and not again from an empty state.** On 29 December 2026 we ran `check.sh` in the same folder on the files of this release. Lean compiled the 7 new files of `Library/Uniform/` and `ClusterFan/Separate.lean`; the other 2,582 files are the same as in `cluster-fan-v1.2` and were not compiled again. The script ended with exit code 0: 468 theorems, only the three standard axioms, `CHECK PASS: ClusterFan`.

The script does not compare the statements with the papers. While step 1 runs, the script prints nothing more; `tail -f .lake/build-ClusterFan.log` in a second terminal shows the progress. The count in this log includes the jobs of Mathlib, so it starts high. The many warnings "imports ... which is designed for use with the module system" are expected.

**No comparison step.** This release has no file that states the main theorems from Mathlib alone, so there is nothing for `lake comparator` to compare, and we did not run it. If you write such a file yourself: `lake comparator` starts the program `bwrap` (package `bubblewrap`), which needs unprivileged user namespaces. In most containers `bwrap` stops with "Creating new namespace failed: Operation not permitted". Then use a machine or a virtual machine that allows them, or add the option `--inadvisably-no-sandbox`, which runs the compiled code without a sandbox.

## Kernel replay

`leanchecker`, which is a part of the Lean toolchain, checks the compiled proofs of a module again with the Lean kernel. We ran it one module per call.

- *This release.* It passed (exit code 0) on the 8 modules that are new or changed since `cluster-fan-v1.2`: the 7 modules of `Library/Uniform/` and `ClusterFan.Separate`. Each call took between 6 and 16 seconds. It checks the declarations of the module itself and does not check its imports again. We set `ulimit -s unlimited` first; with the usual stack, one call on several modules together stopped with a segmentation fault.
- *`cluster-fan-v1.2`.* It passed on the 9 modules that were new or changed in that release, with up to 9.4 GB of memory.
- *`cluster-fan-v1.1`.* It passed on the 22 modules that were new or changed in that release.
- *The files of `cluster-fan-v1`.* It passed on 2,549 of the 2,556 modules, before the last change of these files, which was in comments only, and again on 134 modules after it.
- *Not done.* We did not run it on the compiled files of the build from an empty state, except for the modules that are new or changed in `cluster-fan-v1.2` and in this release. So for the other modules only compiled files of earlier builds of the same Lean code have passed.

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
