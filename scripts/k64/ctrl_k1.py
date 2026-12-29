"""Controllo positivo dei caratteri di k64 (RN-002): con le tabelle di r1_mod25 le somme dei caratteri mod 5 (ζ25^{5·}) di
L_{1,1} su R1'(K) si annullano a K = 2, 3, 4 (N = 14, 19, 24) e non a K = 0, 1 (N = 4, 9)."""
import numpy as np, r1_mod25 as R
for N in (4, 9, 14, 19, 24):
    av, bv = R.lifts(1, 1)
    S = R.charsum(N, *R.P25[0], 1, 1, (5 * av[:1]) % 25, (5 * bv[:1]) % 25)
    print(f"N = {N} (K = {(N - 4) // 5}): somma dei caratteri mod 5 di L_1,1 in F_p = {int(S[0, 0])}")
