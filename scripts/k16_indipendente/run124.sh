#!/bin/sh
# Giro 67: verifica indipendente di L15 a n = 124 con il codice di k16 (scritto alla cieca), senza dump.
cd "$(dirname "$0")"
nice -n 5 python3 pipeline.py 124 > run124.txt 2> run124.err
echo "fine $(date)" >> run124.txt
