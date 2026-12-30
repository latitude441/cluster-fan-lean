#!/usr/bin/env bash
# Compares the 17 theorems that are new in cluster-fan-v1.5 with the statements in the folder compare/, which has no proofs,
# and gives the proofs, with all that they use, to the checkers of `lake comparator`.
# There are two groups, because the files of the second one cannot be imported together with those of the first one.
# Run it after the build (`bash check.sh`).
#   bash compare-new.sh                             with the sandbox `bwrap`
#   bash compare-new.sh --inadvisably-no-sandbox    without a sandbox
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
bin="$(dirname "$(lake env which lean)")"
kernel="Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
group() { # group FOLDER STATEMENTS COUNT "MODULES WITH THE PROOFS" [OPTION]
  local dir=.lake/$1 file=$2 count=$3 modules=$4; shift 4
  mkdir -p "$dir"
  cp "compare/$file.lean" "$dir/VerifyChallenge.lean"
  for m in $modules; do echo "import $m"; done > "$dir/VerifySolution.lean"
  local names; names=$(sed -n 's/^theorem \([A-Za-z0-9_]*\).*/ClusterFan.\1/p' "compare/$file.lean")
  [ "$(echo "$names" | wc -l)" = "$count" ] || { echo "COMPARE FAIL: compare/$file.lean does not have $count statements"; exit 1; }
  local list; list=$(printf '"%s",' $names)
  printf '{"challenge_module": "VerifyChallenge", "solution_module": "VerifySolution", "theorem_names": [%s], "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}\n' "${list%,}" > "$dir/comparator.json"
  lake env lean -o "$dir/VerifyChallenge.olean" "$dir/VerifyChallenge.lean"
  lake env lean -o "$dir/VerifySolution.olean" "$dir/VerifySolution.lean"
  local path; path="$(lake env printenv LEAN_PATH):$PWD/$dir"
  LEAN_PATH="$path" "$bin/leanexport" VerifyChallenge -- $kernel $names > "$dir/challenge.ndjson"
  LEAN_PATH="$path" "$bin/leanexport" VerifySolution -- $kernel $names > "$dir/solution.ndjson"
  lake comparator --config "$dir/comparator.json" --challenge-from-export "$dir/challenge.ndjson" --solution-from-export "$dir/solution.ndjson" --paranoid "$@"
  echo "$count statements agree: compare/$file.lean"
}
group compare-separate NewStatementsSeparate 9 "ClusterFan.Separate" "$@"
group compare-new NewStatements 8 "ClusterFan.PrintedProofs" "$@"
echo "COMPARE PASS: the new theorems"
