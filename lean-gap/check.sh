#!/bin/zsh
# Quick check of Gap/Main.lean against the built projects ../lean and ../lean-pi, without lake.
# 1. stale_check.py: every .olean in the import closure is newer than its .lean (else stop: run lake build there).
# 2. lean with LEAN_PATH on the two build directories; axioms and exit status in axioms.log.
# The reference check is `lake build Gap` then `lake env lean Gap/Main.lean` (lake_check.sh).
setopt pipefail
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
$PY stale_check.py || { echo "stale .olean: run lake build in ../lean and ../lean-pi first"; exit 1; }
PK=${PACKAGES_DIR:-.lake/packages}
LP=""
for p in $PK/*; do LP="$LP$p/.lake/build/lib/lean:"; done
LP="$LP$PWD/../lean/.lake/build/lib/lean:$PWD/../lean-pi/.lake/build/lib/lean"
LEAN=${LEAN:-$(cd ../lean && elan which lean 2>/dev/null || echo lean)}
LEAN_PATH="$LP" "$LEAN" Gap/Main.lean > axioms.log 2>&1
st=$?
echo "lean exit $st $(date '+%d/%m/%Y %H:%M')" >> axioms.log
echo "lean exit $st"
exit $st
