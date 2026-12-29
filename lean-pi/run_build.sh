#!/bin/zsh
# Builds the eight certificates two at a time, then Main and the axioms; log in build.log.
setopt pipefail
cd "$(dirname "$0")"
{
  date
  for pair in "0H 0G" "1H 1G" "2H 2G" "3H 3G"; do
    for c in ${=pair}; do (/usr/bin/time -l lake build Pi.Cert$c > cert_$c.log 2>&1; echo "Cert$c exit $?") & done
    wait
  done
  lake build Pi.Axioms 2>&1 | tail -20
  echo "Axioms exit $?"
  date
} > build.log 2>&1
