#!/usr/bin/env bash
# check.sh: the checks of VERIFY.md. It stops at the first failure.
#   bash check.sh            all four steps
#   bash check.sh files      file hashes and the form of the files; needs no Lean
#   bash check.sh build      lake build, then lake build Library ClusterFan (the rest of the library)
#   bash check.sh axioms     the axioms of 117 theorems and definitions, among them all that the table of README.md names
#   bash check.sh compare    lake comparator: Challenge.lean against Solution.lean
#   bash check.sh ClusterFan    a longer list: build that folder, and compare the axioms of the theorems in its CLAIMS.tsv with its AXIOMS.txt
# The script cannot show that a statement says what the paper says. Read Challenge.lean for that.
# Needs: Linux, bash, git, elan, and for `compare` also bwrap (package bubblewrap). Run `lake exe cache get` before the first build.
# LEAN_NUM_THREADS=4 in front of the command limits the number of threads and so the memory. The logs are in .lake/.
set -euo pipefail
cd "$(dirname "$0")"
fail() { echo "FAIL: $*"; exit 1; }

files() {
  echo "step files: hashes of VERIFY.md, form of the files"
  local n=0 want path have f names k
  # One line of VERIFY.md is `sha256  file` or `sha256  folder/`. The hash of a folder is the sha256 of the sorted list of the hashes of its files.
  while read -r want path; do
    case $path in
      */) [ -d "$path" ] || fail "$path is missing"
          have=$(find "${path%/}" -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum) ;;
      *)  [ -f "$path" ] || fail "$path is missing"; have=$(sha256sum < "$path") ;;
    esac
    [ "${have%% *}" = "$want" ] || fail "the hash of $path is not the one in VERIFY.md"
    n=$((n + 1))
  done < <(grep -E '^[0-9a-f]{64}  ' VERIFY.md)
  [ "$n" -gt 0 ] || fail "VERIFY.md has no hashes"
  for f in $(ls -A); do
    case $f in .git|.lake|VERIFY.md) continue ;; esac
    [ ! -d "$f" ] || f=$f/
    grep -qE "^[0-9a-f]{64}  $f\$" VERIFY.md || fail "$f is not in the list of VERIFY.md"
  done
  echo "  $n hashes agree"
  n=0
  while IFS= read -r -d '' f; do
    n=$((n + 1))
    [ "$(wc -l < "$f")" -le 10000 ] || fail "$f has more than 10000 lines"
    grep -qx 'module' "$f" || fail "$f is not a module"
    [ "$f" = ./Challenge.lean ] || ! grep -qE '(^|[[:space:]])sorry[[:space:]]*$' "$f" || fail "sorry in $f"
  done < <(find . -path ./.lake -prune -o -name '*.lean' -print0)
  echo "  $n Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean"
  names=$(sed -n '/"theorem_names"/,/]/p' comparator.json | grep -oE '"[^"]+"' | tr -d '"' | grep -vx theorem_names)
  for k in $names; do grep -qE "^theorem ${k##*.}( |\$)" Challenge.lean || fail "$k is not in Challenge.lean"; done
  k=$(printf '%s\n' "$names" | wc -l)
  [ "$(grep -cE '(^ *|:= |by )sorry$' Challenge.lean)" -eq "$k" ] || fail "Challenge.lean has a sorry that comparator.json does not name"
  [ "$(sed -n '/"permitted_axioms"/,/]/p' comparator.json | grep -oE '"[^"]+"' | tr -d '"' | grep -vx permitted_axioms | LC_ALL=C sort | tr '\n' ' ')" = "Classical.choice Quot.sound propext " ] ||
    fail "comparator.json permits other axioms"
  echo "  comparator.json: $k theorems, three permitted axioms"
}

mathlib() { [ -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ] || fail "there is no compiled Mathlib; run: lake exe cache get"; }

build() {
  echo "step build: lake build (from an empty build folder this can take one to two hours; log: .lake/check-build.log)"
  mathlib
  { lake build && lake build Library ClusterFan; } > .lake/check-build.log 2>&1 || { grep -E '^error|✖' .lake/check-build.log | head -20; fail "build"; }
  ! grep -E 'declaration uses .sorry' .lake/check-build.log | grep -vE '(^|[ /])Challenge\.lean:' || fail "a proof uses sorry"
  grep 'Build completed' .lake/check-build.log | sed 's/^/  /'
}

axioms_of() { # axioms_of FILE "MODULES" "NAMES"
  local out bad n
  { printf 'import %s\n' $2; printf '#print axioms %s\n' $3; } > ".lake/$1.lean"
  lake env lean ".lake/$1.lean" > ".lake/$1.log" 2>&1 || { grep -i error ".lake/$1.log" | head; fail "Lean could not print the axioms (.lake/$1.log)"; }
  out=$(tr '\n' ' ' < ".lake/$1.log" | sed "s/'[^' ]*' d/\n&/g")
  n=$(printf '%s\n' "$out" | grep -cE "depends on axioms: \[|does not depend on any axioms" || true)
  [ "$n" -eq "$(printf '%s\n' $3 | wc -l)" ] || fail "$n names have an axiom line, not $(printf '%s\n' $3 | wc -l) (.lake/$1.log)"
  bad=$(printf '%s\n' "$out" | sed -n 's/.*depends on axioms: \[\([^]]*\)\].*/\1/p' | tr ',' '\n' | tr -d ' ' | grep . | grep -vxE 'propext|Classical\.choice|Quot\.sound' | sort -u || true)
  [ -z "$bad" ] || fail "other axioms: $bad"
  echo "  $n names, only the axioms propext, Classical.choice, Quot.sound"
}

axioms() {
  echo "step axioms"
  mathlib
  axioms_of check-axioms-1 "
    Solution ShortFan.ConeDeterminant ShortFan.Determinant ShortFan.ExampleA3 ShortFan.Family ShortFan.PrintedOperator ShortFan.Quotient
    ShortFan.RealPoints ShortFan.RealPointsAll ShortFan.Spheres ShortFan.TheoremC" "
    DoubledFan.theorem_A DoubledFan.theorem_B DoubledFan.theorem_C DoubledFan.action_exists DoubledFan.colouring_exists DoubledFan.Linked
    DoubledFan.Fan SHORTFAN.cone_det_A2 SHORTFAN.det_window SHORTFAN.quotient_eig SHORTFAN.example_A3 SHORTFAN.example_A3_printed SHORTFAN.real_points
    SHORTFAN.spheres_all SHORTFAN.cone_det SHORTFAN.family SHORTFAN.family_printed SHORTFAN.charpoly_mo SHORTFAN.theorem_C
    SHORTFAN.real_points_all"
  # Three files, because these modules cannot all be imported together.
  axioms_of check-axioms-2 "
    ClusterFan.Statements ClusterFan.CentralCharge ClusterFan.Completion" "
    ClusterFan.Example_8_1_a ClusterFan.Example_8_1_b ClusterFan.Example_8_1_c ClusterFan.Example_8_3 ClusterFan.Example_8_2_c ClusterFan.Lemma_2_1
    ClusterFan.Lemma_2_4 ClusterFan.Theorem_2_5 ClusterFan.Lemma_2_6 ClusterFan.Lemma_3_12_a ClusterFan.Lemma_3_12_b ClusterFan.Lemma_10_1_a
    ClusterFan.Lemma_10_1_b ClusterFan.Lemma_10_1_c ClusterFan.Lemma_10_1_d ClusterFan.Lemma_3_1 ClusterFan.Lemma_3_2_a ClusterFan.Lemma_3_2_b
    ClusterFan.Lemma_3_3 ClusterFan.Proposition_3_4 ClusterFan.Lemma_3_5 ClusterFan.Theorem_3_6_a ClusterFan.Theorem_3_6_b ClusterFan.Corollary_3_7
    ClusterFan.Lemma_3_8 ClusterFan.Lemma_3_9 ClusterFan.Proposition_3_10 ClusterFan.Corollary_3_11_a ClusterFan.Corollary_3_11_b ClusterFan.Reversal
    ClusterFan.Proposition_3_13 ClusterFan.Theorem_3_14 ClusterFan.Lemma_4_1_a ClusterFan.Lemma_4_1_b ClusterFan.Lemma_4_2 ClusterFan.Lemma_11_9
    ClusterFan.Proposition_4_3_a ClusterFan.Proposition_4_3_b ClusterFan.Proposition_4_3_c ClusterFan.Question_8_9_c ClusterFan.Definition_11_10
    ClusterFan.Cut_spaces_m ClusterFan.Lemma_4_6 ClusterFan.Lemma_4_7_a ClusterFan.Lemma_4_7_b ClusterFan.Lemma_4_7_c ClusterFan.Proposition_11_12
    ClusterFan.Lemma_11_13 ClusterFan.Lemma_4_10 ClusterFan.Theorem_4_15_a ClusterFan.Theorem_4_15_b ClusterFan.Theorem_4_15_c ClusterFan.Lemma_5_1_a
    ClusterFan.Lemma_5_1_b ClusterFan.Lemma_5_2 ClusterFan.Proposition_5_3 ClusterFan.Proposition_5_4 ClusterFan.Proposition_5_5
    ClusterFan.Real_points_one ClusterFan.Lemma_11_24 ClusterFan.Star_one ClusterFan.Lemma_5_6 ClusterFan.Lemma_5_7 ClusterFan.Lemma_5_8_a
    ClusterFan.Lemma_5_8_b ClusterFan.Lemma_5_8_c ClusterFan.Theorem_B_d ClusterFan.Linked_pairs ClusterFan.Remark_5_9_h ClusterFan.Corollary_5_10
    ClusterFan.Lemma_6_1 ClusterFan.Proposition_6_2 ClusterFan.Example_6_5 ClusterFan.Lemma_6_6_a ClusterFan.Lemma_6_6_b ClusterFan.Lemma_6_6_c
    ClusterFan.Theorem_7_1_a ClusterFan.Theorem_7_1_b ClusterFan.Theorem_D_a ClusterFan.Theorem_D_b ClusterFan.Theorem_6_8
    ClusterFan.Isometries_homotopy ClusterFan.Lemma_6_9 ClusterFan.Corollary_6_4_a ClusterFan.Corollary_6_4_b ClusterFan.Lemma_11_31
    ClusterFan.Lemma_11_32 ClusterFan.Stab_quotient GINZHAT.stab_quotient_completion ClusterFan.Cluster_comparison
    GINZHAT.cluster_comparison_completion GINZHAT.comparison_exists"
  axioms_of check-axioms-3 "
    ClusterFan.Separate" "
    ClusterFan.Exchange_lemma ClusterFan.Printed_steps_of_Sections_4_and_5 ClusterFan.Printed_Theorem_4_10 ClusterFan.Printed_Propositions_5_7_to_5_10
    ClusterFan.Solution.Theorem_Main"
}

compare() {
  echo "step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)"
  mathlib
  lake comparator --config comparator.json > .lake/check-compare.log 2>&1 || { grep -E '^error|✖' .lake/check-compare.log | head -20; fail "compare"; }
  grep -q '^Your solution is okay!' .lake/check-compare.log || fail "compare: no verdict in the log"
  grep -E 'accepts the solution|^Your solution is okay!' .lake/check-compare.log | sed 's/^/  /'
}

# claims ClusterFan [--write]: the axioms of every theorem in ClusterFan/CLAIMS.tsv and of its Solution.lean. With --write the list replaces AXIOMS.txt.
claims() {
mkdir -p .lake
paper=${1:-ClusterFan}
mode=${2:-}
[ -f "$paper/CLAIMS.tsv" ] || { echo "FAIL: there is no folder $paper with a CLAIMS.tsv"; exit 2; }

echo "step 1: lake build $paper"
lake build "$paper" > ".lake/build-$paper.log" 2>&1 || { grep -E '^error|✖' ".lake/build-$paper.log" | head -20; echo "FAIL: step 1 (full log: .lake/build-$paper.log)"; exit 3; }
tail -1 ".lake/build-$paper.log"

echo "step 2: axioms"
names=$( { tail -n +2 "$paper/CLAIMS.tsv" | cut -f4 | tr ' ' '\n' | grep -v '^-*$'
           [ ! -f "$paper/Solution.lean" ] || sed -n 's/^theorem \([A-Za-z0-9_]*\).*/\1/p' "$paper/Solution.lean" | sed "s/^/$paper.Solution./"; } | awk '!seen[$0]++')
short=""; [ ! -d "$paper/ShortProofs" ] || short=$(tail -n +2 "$paper/CLAIMS.tsv" | cut -f8 | tr ' ' '\n' | grep -v '^-*$' | awk '!seen[$0]++' || true)
modules=""; [ ! -d "$paper/ShortProofs" ] || modules=$(cd "$paper/ShortProofs" && ls *.lean | sed "s/\.lean$//; s/^/$paper.ShortProofs./")
[ -z "$modules" ] || [ -n "$short" ] || { echo "FAIL: $paper/ShortProofs has modules, but column 8 of CLAIMS.tsv is empty"; exit 4; }
count=$(printf '%s\n' "$names" "$short" | grep -c .)
list() { # list "MODULES" NAMES [FILE]: one line `name: axioms` for each name
  local file=.lake/axioms-${3:-$1}.lean
  { echo "import Lean"
    printf '%s\n' "$1" | sed 's/^/import /'
    echo "open Lean Elab Command"
    echo 'elab "#axioms_of " x:ident : command => do'
    echo '  let n ← liftCoreM <| realizeGlobalConstNoOverload x'
    echo '  let axs ← liftCoreM <| collectAxioms n'
    echo '  IO.println s!"{n}: {", ".intercalate ((axs.map toString).qsort (· < ·)).toList}"'
    printf '%s\n' "$2" | sed 's/^/#axioms_of /'
  } > "$file"
  lake env lean "$file" || { echo "FAIL: step 2 (Lean could not list the axioms in ${3:-$1})" >&2; exit 4; }
}
apart=""; top=Solution; [ -f "$paper/Solution.lean" ] || top=Statements
separate="$paper.Separate"
if [ -f "$paper/Separate.lean" ]; then
  own=$(sed -n "s/^public import \($paper\.[A-Za-z0-9_]*\)$/\1/p" "$paper/Separate.lean")
  apart=$( { sed -n 's/^theorem \([A-Za-z0-9_]*\).*/\1/p' "$paper/Separate.lean" | sed "s/^/$paper./"
             for m in $own; do space=$(sed -n 's/^namespace //p' "$paper/${m#"$paper".}.lean" | head -1); printf '%s\n' "$names" | grep -F "$space." || true; done; } | awk '!seen[$0]++')
  separate=$(printf '%s\n' "$separate" $own)
fi
together=$(cd "$paper" && ls *.lean | sed "s/\.lean$//; s/^/$paper./" | grep -vxF "$separate")
{ list "$together" "$(printf '%s\n' "$names" | grep -vxF "${apart:-none}")" "$paper.$top"
  if [ -n "$apart" ]; then list "$paper.Separate" "$apart"; fi
  if [ -n "$short" ]; then list "$modules" "$short" "$paper.ShortProofs"; fi
} > ".lake/axioms-$paper.txt" || { cat ".lake/axioms-$paper.txt"; exit 4; }
listed=$(wc -l < ".lake/axioms-$paper.txt")
[ "$listed" -eq "$count" ] || { echo "FAIL: step 2 ($listed of $count theorems listed)"; exit 4; }
bad=$(sed 's/^[^:]*: *//' ".lake/axioms-$paper.txt" | tr ',' '\n' | sed 's/^ *//' | grep -v '^$' | grep -vxE 'propext|Classical\.choice|Quot\.sound' | sort -u || true)
[ -z "$bad" ] || { echo "FAIL: step 2 (other axioms: $bad)"; grep -F "$(printf '%s\n' "$bad" | head -1)" ".lake/axioms-$paper.txt" | head; exit 4; }
echo "$listed theorems, only the axioms propext, Classical.choice, Quot.sound"

echo "step 3: $paper/AXIOMS.txt"
if [ "$mode" = --write ]; then cp ".lake/axioms-$paper.txt" "$paper/AXIOMS.txt"; echo "written"
else cmp ".lake/axioms-$paper.txt" "$paper/AXIOMS.txt" || { echo "FAIL: step 3 (the list differs from the committed file)"; exit 5; }; fi
echo "CHECK PASS: $paper"
}

case ${1:-all} in
  all) files; build; axioms; compare ;;
  files|build|axioms|compare) "$1" ;;
  ClusterFan) claims "$@"; exit 0 ;;
  *) sed -n '2,/^set /p' "$0" | grep '^#'; exit 2 ;;
esac
echo "CHECK PASS: ${1:-all}"
