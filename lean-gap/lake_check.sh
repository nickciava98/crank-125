#!/bin/zsh
# Reference check with lake: builds Gap (and, if needed, its imports in ../lean and ../lean-pi), then the axioms.
# Run it when no other lake build is running in ../lean or ../lean-pi. Log: lake_build.log, lake_axioms.log.
setopt pipefail
cd "$(dirname "$0")"
LAKE=${LAKE:-lake}
$LAKE build Gap > lake_build.log 2>&1; b=$?
echo "lake build exit $b $(date '+%d/%m/%Y %H:%M')" >> lake_build.log
[ $b = 0 ] || exit $b
$LAKE env lean Gap/Main.lean > lake_axioms.log 2>&1; a=$?
echo "lake env lean exit $a $(date '+%d/%m/%Y %H:%M')" >> lake_axioms.log
exit $a
