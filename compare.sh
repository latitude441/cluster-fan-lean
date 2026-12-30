#!/usr/bin/env bash
# Compares the eight main theorems of ClusterFan/Solution.lean with the statements of ClusterFan/Challenge.lean
# and gives the proofs, with all that they use, to the checkers of `lake comparator`.
# Run it after the build (`bash check.sh`, or `lake build ClusterFan.Solution`).
#   bash compare.sh                             with the sandbox `bwrap`
#   bash compare.sh --inadvisably-no-sandbox    without a sandbox
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
bin="$(dirname "$(lake env which lean)")"
dir=.lake/compare
mkdir -p "$dir"
names=$(sed -n 's/^def \(Theorem_[A-Za-z]*\) : Prop.*/\1/p' ClusterFan/Challenge.lean)
[ "$(echo "$names" | wc -l)" = 8 ] || { echo "COMPARE FAIL: Challenge.lean does not have eight statements"; exit 1; }
{ echo "import ClusterFan.Challenge"
  for n in $names; do echo "theorem ClusterFan.Solution.$n : ClusterFan.Challenge.$n := sorry"; done; } > "$dir/VerifyChallenge.lean"
full=$(for n in $names; do echo "ClusterFan.Solution.$n"; done)
list=$(printf '"%s",' $full)
printf '{"challenge_module": "VerifyChallenge", "solution_module": "ClusterFan.Solution", "theorem_names": [%s], "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}\n' "${list%,}" > "$dir/comparator.json"
lake env lean -o "$dir/VerifyChallenge.olean" "$dir/VerifyChallenge.lean"
path="$(lake env printenv LEAN_PATH):$PWD/$dir"
kernel="Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
LEAN_PATH="$path" "$bin/leanexport" VerifyChallenge -- $kernel $full > "$dir/challenge.ndjson"
LEAN_PATH="$path" "$bin/leanexport" ClusterFan.Solution -- $kernel $full > "$dir/solution.ndjson"
lake comparator --config "$dir/comparator.json" --challenge-from-export "$dir/challenge.ndjson" --solution-from-export "$dir/solution.ndjson" --paranoid "$@"
echo "COMPARE PASS: ClusterFan"
