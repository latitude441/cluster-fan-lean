#!/usr/bin/env bash
# replay-seven.sh: run it after check.sh. leanchecker stops with a segmentation fault (return code 139) on seven copied third-party
# files that are written in the "module" style. This script compiles an ordinary copy of each one and runs leanchecker on the copy.
# Only the module header words are removed; the number of changed lines is printed, and .lake/replay-seven/M*.diff shows them.
# One more change is necessary in the copy of Topology/PathSpace/Moore.lean: in the Monoid instance of MooreLoopSpace, four arguments `_`
# that stand for proofs are written as `(by simp)`, because Lean does not fill them in outside the "module" style.
# What passes is the ordinary copy, not the compiled module file that the other files of Library/ import.
set -eu; cd "$(dirname "$0")"; R="$PWD/.lake/replay-seven"; mkdir -p "$R/src/Replay" "$R/out/Replay"; i=0
LC="$(lake env lean --print-prefix)/bin/leanchecker"; [ -x "$LC" ] || { echo "FAIL: there is no $LC"; exit 2; }
for m in AlgebraicTopology/Cohomology/UniversalCoefficient AlgebraicTopology/Disk Analysis/Normed/Module/Ball CategoryTheory/ObjectProperty \
         LinearAlgebra/BilinearForm/Isometry Topology/PathSpace/Moore Topology/UnitInterval; do
  i=$((i+1)); s="Library/ThirdParty/TauCeti/$m.lean"; t="$R/src/Replay/M$i.lean"
  sed -e '/^module[[:space:]]*$/d' -e 's/^public import /import /' -e 's/^public section/section/' -e 's/^public noncomputable section/noncomputable section/' "$s" > "$t"
  if [ "$m" = Topology/PathSpace/Moore ]; then
    sed -i -e 's/ext (MoorePath.trans_assoc _ _ _ _ _)$/ext (MoorePath.trans_assoc _ _ _ (by simp) (by simp))/' \
      -e 's/ext (MoorePath.refl_trans _ _)$/ext (MoorePath.refl_trans _ (by simp))/' -e 's/ext (MoorePath.trans_refl _ _)$/ext (MoorePath.trans_refl _ (by simp))/' "$t"
  fi
  diff "$s" "$t" > "$R/M$i.diff" || true; echo "$s: $(grep -c '^[<>]' "$R/M$i.diff") changed diff lines"
  lake env lean -DmaxHeartbeats=0 -R "$R/src" -o "$R/out/Replay/M$i.olean" "$t" > "$R/M$i.build.log" 2>&1 || { echo "FAIL compile $s"; exit 1; }
  lake env bash -c "LEAN_PATH=\"$R/out:\$LEAN_PATH\" \"$LC\" Replay.M$i" > "$R/M$i.check.log" 2>&1 || { echo "FAIL $s"; exit 1; }
  echo "PASS $s"
done
