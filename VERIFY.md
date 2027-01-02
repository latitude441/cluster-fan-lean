# How to check this release

Lean proofs for the paper *A complete simplicial fan from pairs of clusters* by W. J. Cahill (January 2027). This page is for the release `cluster-fan-v1.12`.

## 1. What is proved, and what is compared

Let `W` be a finite irreducible real reflection group, `n` its rank and `h` its Coxeter number. The compared theorems are:

- `DoubledFan.theorem_A` (Theorem A): the cones of the pairs of linked faces form a complete simplicial fan in the complexified reflection representation, with `|W| Cat(W)²` maximal cones; the theorem also gives its rays and its symmetries.
- `DoubledFan.theorem_B` (Theorem B): the determinant given by two clusters and an angle is not zero, and keeps its sign, for all positive angles below `π/(h+1)`; this bound is sharp.
- `DoubledFan.theorem_C` (Theorem C): the faces that a group element composed with a dihedral symmetry maps to themselves form a homotopy Cohen-Macaulay complex; the theorem also gives the dimensions, and a duality for the reflections.
- `DoubledFan.action_exists` and `DoubledFan.colouring_exists`: the action by reflections and the colouring of the diagram, which the three theorems take as given, exist.

`Challenge.lean` states these results from Mathlib definitions only, and each proof there is `sorry`. `Solution.lean` has the same 5 theorems with proofs. The program `lake comparator` checks that the statements agree, that the proofs use only the permitted axioms, and that the Lean kernel accepts them.

The other statements in the table of `README.md` have Lean proofs too, but `Challenge.lean` does not state them, and the comparison does not cover them. This holds also for `SHORTFAN.cone_det_A2`, the determinant of a maximal cone in Example 1.4. The section "How the statements differ in form from the print" of `README.md` is part of what you must read.

Lean cannot tell you whether a statement says what the paper says. For that, read `Challenge.lean`.

Two statements were new in `cluster-fan-v1.9`: Proposition 5.7 for every linked pair (`SHORTFAN.real_points_all`), and Corollary 8.8 of the second paper for the complete Ginzburg algebra (`GINZHAT.stab_quotient_completion`). `README.md` describes them. `Challenge.lean` does not state them, and the comparison does not cover them; for these, read the statements in `ShortFan/RealPointsAll.lean` and `ClusterFan/Completion.lean`.

Three statements were new in `cluster-fan-v1.10`, and they too are not in `Challenge.lean`: `GINZHAT.comparison_exists` in `ClusterFan/Completion.lean`, which is Theorem 9.4 of Bridgeland and Ruddat for the quivers of type A, D and E together with the existence of its data, and `ClusterFan.Hypotheses.orientation` and `ClusterFan.Hypotheses.oriented_system` in `ClusterFan/MainTheorems/Hypotheses.lean`. `README.md` says what they say and what they do not say.

**Axioms.** The proofs use only the three standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. `sorryAx`, the sign of a missing proof, is not among them.

## 2. Commands

You need Linux, `git`, `bash` and [elan](https://github.com/leanprover/elan); the last step also needs `bwrap` (package `bubblewrap`). The versions of Lean and Mathlib are in `lean-toolchain` and `lake-manifest.json`. `LEAN_NUM_THREADS=4` in front of a command limits the number of threads and so the memory. One file of the library (`Library/Steps/Rem3.lean`) needed about 42 GB of memory in an earlier build.

```bash
bash check.sh files      # hashes and form of the files; needs no Lean
lake exe cache get       # compiled Mathlib
bash check.sh build      # lake build, then lake build Library ClusterFan
bash check.sh axioms     # the axioms of 117 names, among them all but two of the Lean names in the table of README.md
bash check.sh compare    # lake comparator --config comparator.json
```

`bash check.sh` alone does the four steps in this order. `bash check.sh ClusterFan` is a longer axiom check: it takes the 499 theorems that `ClusterFan/` lists in `CLAIMS.tsv` and `Solution.lean`, with the numbers of a longer version of the paper, and compares the result with `ClusterFan/AXIOMS.txt`. It ends with `CHECK PASS: ClusterFan`. The two names of the table of `README.md` that only this longer check covers are `ClusterFan.Time_bounds` and `ClusterFan.Lemma_4_9`; we added them to the table after the runs of section 4, and the comment at the top of `check.sh` does not name this exception.

## 3. Expected output

```text
step files: hashes of VERIFY.md, form of the files
  16 hashes agree
  2726 Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean
  comparator.json: 5 theorems, three permitted axioms
step build: lake build (from an empty build folder this can take one to two hours; log: .lake/check-build.log)
  Build completed successfully (22830 jobs).
  Build completed successfully (23585 jobs).
step axioms
  20 names, only the axioms propext, Classical.choice, Quot.sound
  92 names, only the axioms propext, Classical.choice, Quot.sound
  5 names, only the axioms propext, Classical.choice, Quot.sound
step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)
  Lean default kernel accepts the solution
  Your solution is okay!
CHECK PASS: all
```

If a step fails, the script prints a line that starts with `FAIL:` and stops with an exit code that is not 0. The numbers of jobs can differ a little from one run to the next. The build log has a warning for each `sorry` in `Challenge.lean`; this is correct.

## 4. What was run on these files

### This release, `cluster-fan-v1.12`

This release changes only texts: this page, `README.md`, `CITATION.cff`, `formalization.yaml`, and `CORRESPONDENCE.md` and `READERS.md` in `ClusterFan/`. They now say that the author compared the formal statements of the main theorems with the printed ones. All 2726 Lean files, `comparator.json`, `check.sh`, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are those of `cluster-fan-v1.11` and of `cluster-fan-v1.10`, byte for byte, so the runs on `cluster-fan-v1.10` that are described below are runs on the Lean files of this release. Lean was not run again. `bash check.sh files` was run on the files of this release on 1 January 2027, and it passes.

### The release `cluster-fan-v1.11`

That release changes only texts: this page, `README.md`, `CITATION.cff`, `formalization.yaml` and `ClusterFan/PROOF-ROUTES.tsv`. All 2726 Lean files, `comparator.json`, `check.sh`, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are those of `cluster-fan-v1.10`, byte for byte, so the runs on `cluster-fan-v1.10`, which the next part describes, are runs on its Lean files. Lean was not run again. `bash check.sh files` was run on the files of that release on 1 January 2027, and it passes.

### Runs on the release `cluster-fan-v1.10`

That release changes three Lean files of `cluster-fan-v1.9`: `Completion.lean`, `MainTheorems/Hypotheses.lean` and `PresentNumbers.lean` in `ClusterFan/`, with the three new theorems, one tool for them (`ClusterFan.Hypotheses.card_arrow`) and one new alias. The other 2723 Lean files, among them `Challenge.lean` and `Solution.lean`, and the settings are those of `cluster-fan-v1.9`, byte for byte. `check.sh` has one more name in its list. All 2726 Lean files were compiled again. All runs in this table are of 1 January 2027, on the Lean files, the settings and the `check.sh` that section 5 lists; they are the same in `cluster-fan-v1.10`, in `cluster-fan-v1.11` and in this release.

| Command | Result |
|---|---|
| `lake build` of `Challenge`, `Solution`, `ShortFan`, `Library` and `ClusterFan` from an empty build folder: only the compiled Mathlib was there | pass: all 2726 Lean files, 0 errors, two calls with 23293 and 23616 jobs, 106 minutes with `LEAN_NUM_THREADS=24`, while other builds ran on the same machine |
| `bash check.sh` (the four steps in one call, on that build) | `CHECK PASS: all`, with the output of section 3: 16 hashes; 22830 and 23585 jobs; 20, 92 and 5 names; the Lean kernel accepts |
| `bash check.sh ClusterFan` | `CHECK PASS: ClusterFan`, 499 theorems |
| `lake comparator` with two more kernels (con-ron and NanoDa) | the Lean kernel, con-ron and NanoDa accept the five compared theorems |
| `GINZHAT.comparison_exists`, exported with `leanexport` with all that it uses; `lake comparator` with this one export as challenge and as solution | con-ron, NanoDa and the Lean kernel accept the export (104028 declarations). The Lean kernel needed more than 20 minutes. It was the last of these runs to end, when the texts were already being corrected; it reads only the export, which was made before that from the finished build. The Lean kernel also accepted the theorem in the build and in the run of `leanchecker` below. |
| the same for `ClusterFan.Hypotheses.orientation` and `ClusterFan.Hypotheses.oriented_system` | the Lean kernel, con-ron and NanoDa accept the export (18841 declarations) |
| `#print axioms` for the three new theorems | `propext`, `Classical.choice` and `Quot.sound` only |
| `leanchecker` on each of the three changed modules | pass, 3 of 3 |
| the comparison with a changed statement in `Challenge.lean`: the bound `π/(h+2)` in the place of `π/(h+1)` in Theorem B | refused, as it must be: "Challenge and solution theorem statement do not match: 'DoubledFan.theorem_B'" |

The rows on exports have the same file on both sides. So these runs test the proofs, and not what the statements say. The runs of the last four rows were made on a copy of the finished build.

After these runs only texts changed: this page, `README.md`, `STATEMENT-MAP.tsv`, `CITATION.cff`, `formalization.yaml`, and `CORRESPONDENCE.md`, `PAPERS.tsv`, `CLAIMS.tsv`, `PROOF-ROUTES.tsv` and `WhatTheStatementsMean.md` in `ClusterFan/`. The list of names in `CLAIMS.tsv` is the one that was checked. Then `bash check.sh files` was run again, and it passes. The machine and the wrapper of `bwrap` were of the kind that the last part of this section describes. AI agents started the commands and wrote this page.

### Runs on the release `cluster-fan-v1.9`

That release adds 63 Lean files to `cluster-fan-v1.8` and changes one (`ClusterFan/PresentNumbers.lean`, four new aliases). The other 2662 Lean files are, byte for byte, those of `cluster-fan-v1.8`. All 2726 Lean files were compiled from an empty build folder; only the compiled Mathlib was there before. `check.sh`, the comparison with three kernels and the comparison with a changed statement were then run on that build. The last four rows of the table are runs on an earlier build of the same Lean files, which took the compiled files of the 2662 unchanged files from the `cluster-fan-v1.8` build.

| Command | Run on the files of that release | Result |
|---|---|---|
| `lake build Challenge Solution ShortFan Library ClusterFan` from an empty build folder | yes, 1 January 2027 | pass: all 2726 Lean files, 23616 jobs, 0 errors, 84 minutes on at most 16 processor threads in 7 runs of the command, each of which continued the one before |
| `bash check.sh` (the four steps in one call, on that build) | yes, 1 January 2027 | pass: 16 hashes; 22830 and 23585 jobs; 20, 91 and 5 names; the Lean kernel accepts |
| `bash check.sh ClusterFan` | yes, 1 January 2027 | pass, 498 theorems |
| `lake comparator` with two more kernels (con-ron and NanoDa) | yes, 1 January 2027 | the Lean kernel, con-ron and NanoDa accept the five compared theorems |
| the comparison with a changed statement in `Challenge.lean`: the bound `π/(h+2)` in the place of `π/(h+1)` in Theorem B | yes, 1 January 2027 | refused, as it must be: "Challenge and solution theorem statement do not match: 'DoubledFan.theorem_B'" |
| earlier build: `lake build Challenge Solution ShortFan`, then `lake build Library ClusterFan`, on the compiled files of `cluster-fan-v1.8` | yes, 1 January 2027 | pass: 22830 and 23585 jobs, 0 errors |
| `leanchecker` on each of the 64 new or changed modules | yes, 1 January 2027 | pass, 64 of 64 |
| `con-ron --verified` and NanoDa on `SHORTFAN.real_points_all`, and on the four new theorems for Corollary 8.8 with `GINZHAT.self_completion`, each with all that it uses, as `leanexport` writes it | yes, 1 January 2027 | both accept both exports (57070 and 104027 declarations) |
| two changed forms of the new theorems: a lift at the time 1 in the place of 0 in Proposition 5.7; an algebra that is not asked to be a completion in Corollary 8.8 | yes, 1 January 2027 | Lean refuses both, as it must |

The machine was a rented Linux server with the wrapper of `bwrap` that the last part of this section describes. AI agents started the commands and wrote this page. The first runs of `lake build` from the empty folder stopped at `Library/Steps/Rem3.lean`, because the machine had too little free memory; the last run continued them when more memory was free. No file of the release changed between these runs. After all the runs only this page and `README.md` changed.

AI readers who saw only the statements and their definitions read `SHORTFAN.real_points_all` and `GINZHAT.stab_quotient_completion`, and other AI agents compared the readings with the print. `README.md` gives the result. This is not a check by a person, and it is not a part of the comparison with `Challenge.lean`.

### Runs on the release `cluster-fan-v1.8`

| Command | Run on the files of that release | Result |
|---|---|---|
| `lake build Challenge Solution ShortFan Library ClusterFan` from an empty build folder | yes, 1 January 2027 | pass: all 2663 Lean files, 23490 jobs, 0 errors |
| `bash check.sh` (the four steps in one call) | yes, 1 January 2027 | pass: 16 hashes; 22828 and 23461 jobs; 19, 87 and 5 names; the Lean kernel accepts |
| `bash check.sh ClusterFan` | yes, 1 January 2027 | pass, 494 theorems |
| `con-ron --verified` (the program of Lean v4.37.0-rc2) and NanoDa on the export of `Solution.lean` that `leanexport` writes | yes, 1 January 2027 | both accept all 132710 declarations |

The machine and the wrapper of `bwrap` were those that the next part describes. The build was stopped twice and continued without a change of a file. Then one file, `Library/Uniform/Sufficiency.lean`, failed, because two deprecated lemma names gave warnings and the file treats warnings as errors. We replaced the two names in its proofs, and the build was continued; no other file changed. AI agents started the commands and wrote this page. After these runs only this page and `README.md` changed. The other runs of the next part, with con-leche and lean4lean and with changed statements, were not repeated on this release.

### Runs on the release `cluster-fan-v1.7`

This part is the record of that release. Between it and `cluster-fan-v1.8` the changes in the Lean files are: two options (`backward.privateInPublic`) deleted in 1,660 files, 122 left-over `#print axioms` and `#check` lines deleted, two calls of the search tactic `exact?` replaced by the term that was already there, two deprecated lemma names replaced by the new ones in the proofs of one file (`Library/Uniform/Sufficiency.lean`), one time limit, the linter and display options of some files, and comments.

| Command | Run on the files of that release | Result |
|---|---|---|
| `lake build Library ClusterFan ShortFan Challenge Solution` from an empty build folder | yes, 31 December 2026, before the last changes of comments | pass: all 2663 Lean files, 23490 jobs, 0 errors, 63 minutes with `LEAN_NUM_THREADS=22` |
| `bash check.sh` (the four steps in one call, on the final files) | yes, 31 December 2026 | pass, 12 minutes |
| `bash check.sh files` | yes, 31 December 2026 | pass |
| `bash check.sh build` | yes, 31 December 2026 | pass, 22828 and 23461 jobs |
| `bash check.sh axioms` | yes, 31 December 2026 | pass, 19, 87 and 5 names |
| `bash check.sh compare` | yes, 31 December 2026 | pass, the Lean kernel accepts |
| `bash check.sh ClusterFan` | yes, 31 December 2026 | pass, 494 theorems |
| `lake comparator --config comparator.json --paranoid` | yes, 31 December 2026, before the last changes; the files that changed after it are not used by the comparison, or only their first comments changed | con-ron, con-leche, NanoDa, lean4lean and the Lean kernel accept |
| the comparison of `Challenge.lean` with an unproved copy of its theorems | yes, 31 December 2026, before the last changes | refused because of `sorryAx`, as it must be |
| the comparison with a changed statement in `Challenge.lean`: the bound `π/(h+2)` in the place of `π/(h+1)` in Theorem B | yes, 31 December 2026, before the last changes of comments | refused, as it must be: "Challenge and solution theorem statement do not match: 'DoubledFan.theorem_B'" |
| `bash check.sh files` with a changed file, and with an additional `sorry` in `Challenge.lean` | yes, 31 December 2026, before the last changes of comments | both refused, as they must be |

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. Other builds ran on the server at the same time. Mathlib was not built there: its compiled files came from `lake exe cache get`. After the build from an empty folder only texts changed, and the comments at the top of 12 files in `Library/Steps/`: `Periodcite.lean`, and the 11 files `Ncfull.lean`, `Ncfull/Part1.lean`, `P1hochk.lean`, `P1l34.lean`, `P1l44srs.lean`, `P1l61.lean`, `P1signrs/Part1.lean`, `P1t23c.lean`, `P3t95h.lean`, `S9top.lean` and `Vi97.lean`, which got the notices for their third-party parts. Lean compiled the changed files again; then `bash check.sh` and `bash check.sh ClusterFan` were run again on the final files and passed.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
e057ff56bb7e4cb54ccb234ff1c3da9827f8e5f826a8007aaa101c6353fc3fd0  .gitignore
00778d6e44103d856a871191e98537ce6bce9be550188b27150d6d10e2f9b11e  CITATION.cff
d9330229e60e3a3e96568231d7f03d52b7b74b9c8ee538766219645ffc015f97  Challenge.lean
677b84d692adff4a7980317a40782206fd74ed34be324e16b0397cb5a0c7eb3b  ClusterFan/
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
a69c6738ce8d6d5551415fa4969dfcb7df95bd4678416e41117aedd9e8eaa73e  Library/
938262d6cf7696abd32c9bacae34c117b071526d0e36e7e4138c387eb2e01ea7  README.md
977b531e53eb3a541de09947a00f03ad6e982d5ff631b631c40bee45bad30877  STATEMENT-MAP.tsv
8a71771dfe4299e8d4edef11aec0071b1cb7e00661a64e607455529b24d1979a  ShortFan/
a89d0b553520c3b38feaf2669b0dfbc87fc8bb1899e407fc1420ce9084527bd2  Solution.lean
d345add52fbfcfdf4bb6ed52e2bf72b04e95841f13812e5ec28fbf0a703426ea  check.sh
fbc44bb63da7cb948da144005c3ce2347c90d277572cbe016b58cb21fc1ba459  comparator.json
1bd6a8eadbdc9b453e1e3453814fd3bf542106b83c621ff2e6c744b471aa192b  formalization.yaml
bbac8ad0888d81441574ec5d7e2df9e58623ad96d231e0bac59a25d69643db88  lake-manifest.json
a8b604b20317da5ab41338f4c680ba639158878e5855bf6fa133352925375526  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
```
