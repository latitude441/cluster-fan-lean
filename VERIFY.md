# How to check this release

Lean proofs for the paper *A complete simplicial fan from pairs of clusters* by W. J. Cahill (December 2026). This page is for the release `cluster-fan-v1.8`.

## 1. What is proved, and what is compared

Let `W` be a finite irreducible real reflection group, `n` its rank and `h` its Coxeter number. The compared theorems are:

- `DoubledFan.theorem_A` (Theorem A): the cones of the pairs of linked faces form a complete simplicial fan in the complexified reflection representation, with `|W| Cat(W)²` maximal cones; the theorem also gives its rays and its symmetries.
- `DoubledFan.theorem_B` (Theorem B): the determinant given by two clusters and an angle is not zero, and keeps its sign, for all positive angles below `π/(h+1)`; this bound is sharp.
- `DoubledFan.theorem_C` (Theorem C): the faces that a group element composed with a dihedral symmetry maps to themselves form a homotopy Cohen-Macaulay complex; the theorem also gives the dimensions, and a duality for the reflections.
- `DoubledFan.action_exists` and `DoubledFan.colouring_exists`: the action by reflections and the colouring of the diagram, which the three theorems take as given, exist.

`Challenge.lean` states these results from Mathlib definitions only, and each proof there is `sorry`. `Solution.lean` has the same 5 theorems with proofs. The program `lake comparator` checks that the statements agree, that the proofs use only the permitted axioms, and that the Lean kernel accepts them.

The other statements in the table of `README.md` have Lean proofs too, but `Challenge.lean` does not state them, and the comparison does not cover them. This holds also for `SHORTFAN.cone_det_A2`, the determinant of a maximal cone in Example 1.4. The section "How the statements differ in form from the print" of `README.md` is part of what you must read.

Lean cannot tell you whether a statement says what the paper says. For that, read `Challenge.lean`.

**Axioms.** The proofs use only the three standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. `sorryAx`, the sign of a missing proof, is not among them.

## 2. Commands

You need Linux, `git`, `bash` and [elan](https://github.com/leanprover/elan); the last step also needs `bwrap` (package `bubblewrap`). The versions of Lean and Mathlib are in `lean-toolchain` and `lake-manifest.json`. `LEAN_NUM_THREADS=4` in front of a command limits the number of threads and so the memory. One file of the library (`Library/Steps/Rem3.lean`) needed about 42 GB of memory in an earlier build.

```bash
bash check.sh files      # hashes and form of the files; needs no Lean
lake exe cache get       # compiled Mathlib
bash check.sh build      # lake build, then lake build Library ClusterFan
bash check.sh axioms     # the axioms of 111 names, among them all Lean names in the table of README.md
bash check.sh compare    # lake comparator --config comparator.json
```

`bash check.sh` alone does the four steps in this order. `bash check.sh ClusterFan` is a longer axiom check: it takes the 494 theorems that `ClusterFan/` lists in `CLAIMS.tsv` and `Solution.lean`, with the numbers of a longer version of the paper, and compares the result with `ClusterFan/AXIOMS.txt`. It ends with `CHECK PASS: ClusterFan`.

## 3. Expected output

```text
step files: hashes of VERIFY.md, form of the files
  16 hashes agree
  2663 Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean
  comparator.json: 5 theorems, three permitted axioms
step build: lake build (from an empty build folder this can take one to two hours; log: .lake/check-build.log)
  Build completed successfully (22828 jobs).
  Build completed successfully (23461 jobs).
step axioms
  19 names, only the axioms propext, Classical.choice, Quot.sound
  87 names, only the axioms propext, Classical.choice, Quot.sound
  5 names, only the axioms propext, Classical.choice, Quot.sound
step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)
  Lean default kernel accepts the solution
  Your solution is okay!
CHECK PASS: all
```

If a step fails, the script prints a line that starts with `FAIL:` and stops with an exit code that is not 0. The numbers of jobs can differ a little from one run to the next. The build log has a warning for each `sorry` in `Challenge.lean`; this is correct.

## 4. What was run on these files

### Runs on this release, `cluster-fan-v1.8`

| Command | Run on these files | Result |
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
477a6dc8ea9abd69f7eb42fcab0c198e6a55e33dc61bc4593062515f71458235  CITATION.cff
d9330229e60e3a3e96568231d7f03d52b7b74b9c8ee538766219645ffc015f97  Challenge.lean
9e88b1e46567cb0020a1dcc7ce1e0dd1dc87d6418789fa3d91d5e7294488c4f4  ClusterFan/
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
0da9379accc41c65034be53874c12144422b6e8000c2deca29fe90bd5596ced2  Library/
36d564780247b1b30043cc9c2877067641154783a98027482892b075cf63e9fa  README.md
55f1bc997c643953f47c27c6328fd15e99d474140b4a49dee63036d123c34d3f  STATEMENT-MAP.tsv
2f03447265c8687f73db844388613cc8e3a33e3a19d36fa49571c0808dd241d1  ShortFan/
a89d0b553520c3b38feaf2669b0dfbc87fc8bb1899e407fc1420ce9084527bd2  Solution.lean
471375191b532eec66a674f99376f02709727ec36df79dcef7f67c94f33fd764  check.sh
fbc44bb63da7cb948da144005c3ce2347c90d277572cbe016b58cb21fc1ba459  comparator.json
14b602a53f4ab08afcf86647ea4a8bfef06753d115e6632404bdeef751cb0b05  formalization.yaml
bbac8ad0888d81441574ec5d7e2df9e58623ad96d231e0bac59a25d69643db88  lake-manifest.json
a8b604b20317da5ab41338f4c680ba639158878e5855bf6fa133352925375526  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
```
