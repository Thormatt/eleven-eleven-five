#!/usr/bin/env bash
# Reproduce the Lean proof of the (11,11,5) residual theorem from a clean checkout.
#
#   repro/reproduce.sh [LOGDIR]
#
# Needs: elan (https://github.com/leanprover/elan), git, python3, curl, about 25 GB of disk.
# Steps (each logged to LOGDIR; any failure stops the run with a nonzero exit):
#   1. record commit, cleanliness and toolchain
#   2. scan the import closure for sorry / axiom / kernel bypass / native code
#   3. lake exe cache get            (prebuilt Mathlib at the pinned revision); locate leanchecker
#   4. lake build Proofs.Beal.ElevenResidual Challenge Solution
#   5. leanchecker: re-check every project module in the closure with the kernel
#   6. repro/StatementCheck.lean: the target statement, closed by the theorem,
#      and its axioms must be exactly [propext, Classical.choice, Quot.sound]
#
# REPRO_SAVE_DISK=1 (optional): delete the downloaded Mathlib archives once they are unpacked
# (saves about 5 GB). The build itself is always a plain `lake build` of the pinned commit.
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=Proofs.Beal.ElevenResidual
LOGDIR=${1:-repro-logs-$(date -u +%Y%m%dT%H%M%SZ)}
mkdir -p "$LOGDIR"; LOGDIR=$(cd "$LOGDIR" && pwd)
# Refuse a used log directory, so a failed retry can never leave stale logs from an earlier run.
if [ -n "$(ls -A "$LOGDIR")" ]; then echo "LOGDIR $LOGDIR is not empty; use a fresh directory" >&2; exit 2; fi
SUMMARY=$LOGDIR/SUMMARY.txt; : > "$SUMMARY"
say() { echo "$*" | tee -a "$SUMMARY"; }
fail() { say "FAIL: $*"; exit 1; }
t0=$(date +%s)

say "== 1. provenance"
say "commit: $(git rev-parse HEAD 2>/dev/null || echo 'not a git checkout')"
if git rev-parse HEAD >/dev/null 2>&1; then
  dirty=$(git status --porcelain --untracked-files=no | wc -l | tr -d ' ')
  say "tracked files modified: $dirty"; [ "$dirty" = 0 ] || fail "working tree has modified tracked files"
fi
say "lean-toolchain: $(cat lean-toolchain)"
say "uname: $(uname -srm)"

say "== 2. source scan of the import closure"
python3 repro/closure.py "$ROOT" > "$LOGDIR/closure.txt"
n=$(wc -l < "$LOGDIR/closure.txt" | tr -d ' ')
say "project modules in closure: $n"
pat='\bsorry\b|^\s*axiom\b|\bopaque\b|\bunsafe\b|implemented_by|@\[extern|native_decide|ofReduceBool|skipKernelTC'
files=(); while read -r m; do files+=("${m//.//}.lean"); done < "$LOGDIR/closure.txt"
rc=0; grep -nE "$pat" -- "${files[@]}" > "$LOGDIR/scan.txt" || rc=$?
[ "$rc" = 1 ] || fail "forbidden construct in sources, or grep error rc=$rc (see scan.txt)"
say "scan ok (no sorry/axiom/opaque/unsafe/implemented_by/extern/native_decide/ofReduceBool/skipKernelTC)"

say "== 3. lake exe cache get"
lake exe cache get > "$LOGDIR/cache.log" 2>&1 || fail "cache get (see cache.log)"
if [ "${REPRO_SAVE_DISK:-0}" = 1 ]; then rm -rf "${XDG_CACHE_HOME:-$HOME/.cache}/mathlib"; say "removed Mathlib download archives"; fi
say "lean: $(lake env lean --version)"
LC="$(lake env lean --print-prefix)/bin/leanchecker"
[ -x "$LC" ] || fail "leanchecker not found in the toolchain ($LC)"
say "leanchecker: $LC"

say "== 4. lake build $ROOT Challenge Solution"
s=$(date +%s)
lake build "$ROOT" Challenge Solution > "$LOGDIR/build.log" 2>&1 || fail "build (see build.log)"
say "build ok ($(( $(date +%s) - s ))s)"

say "== 5. leanchecker on every closure module"
bad=0; s=$(date +%s); : > "$LOGDIR/leanchecker.log"
while read -r m; do
  if out=$(lake env "$LC" "$m" 2>&1); then echo "$m ok" >> "$LOGDIR/leanchecker.log"
  else bad=$((bad+1)); { echo "$m FAILED"; echo "$out" | head -20; } >> "$LOGDIR/leanchecker.log"; fi
done < "$LOGDIR/closure.txt"
[ "$bad" = 0 ] || fail "leanchecker rejected $bad module(s) (see leanchecker.log)"
say "leanchecker ok: $n modules ($(( $(date +%s) - s ))s)"

say "== 6. statement and axiom check"
lake env lean repro/StatementCheck.lean > "$LOGDIR/statement.log" 2>&1 || fail "StatementCheck.lean (see statement.log)"
std="[propext, Classical.choice, Quot.sound]"
flat=$(tr -d '\n' < "$LOGDIR/statement.log" | sed 's/  */ /g')
for t in ElevenElevenFive.residual_case \
         BealConjecture.beal_conjecture.variants.eleven_eleven_five_residual \
         BealConjecture.eleven_eleven_five_of_papers \
         Proofs.Beal.ElevenResidual.eleven_residual; do
  echo "$flat" | grep -qF "'$t' depends on axioms: $std" || fail "axioms of $t are not exactly $std"
  say "axioms ok: $t"
done
if grep -q "sorryAx" "$LOGDIR/statement.log"; then fail "sorryAx appears"; fi

say "== PASS ($(( $(date +%s) - t0 ))s total). Logs: $LOGDIR"
