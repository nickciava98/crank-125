#!/bin/zsh
cd ../../lean
date
/usr/bin/time -p lake build Crank.K125.AutoK0 Crank.K125.AutoK1 Crank.K125.AutoK2 Crank.K125.AutoK3 Crank.K125.AutoK4 Crank.K125.AutoK5 Crank.K125.AutoK6 Crank.K125.AutoK7 2>&1 | grep -v "^trace\|LEAN_PATH"
date
/usr/bin/time -p lake build Crank.K125.AutoK 2>&1 | grep -v "^trace\|LEAN_PATH"
date
echo FINE
