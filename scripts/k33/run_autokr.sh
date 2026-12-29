#!/bin/zsh
cd ../../lean
date
/usr/bin/time -p lake build Crank.K125.AutoK Crank.K125.AutoR 2>&1 | grep -v "^trace\|LEAN_PATH\|linter\|warning\|^$\|^Note"
date
echo FINE
