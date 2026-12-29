"""k67: rapporto fra |A₀(7)(K)| e p(49K+47)/49 modulo 7 (K ≤ KMAX), e fra |R₁(7)(K)| e p/49: costante?"""
import sys
sys.argv = [sys.argv[0], sys.argv[1]]
src = open('t7_counts.py').read().split('pfull = pv(')[0]
exec(src)
pfull = pv(49 * KMAX + 47)
rat = set(); ratR = set()
for K in range(KMAX + 1):
    Nk = 7 * K + 5; n = 49 * K + 47
    q = (pfull[n] // 49) % 7
    if q:
        rat.add(A0[Nk] * pow(q, -1, 7) % 7); ratR.add(R1[Nk] * pow(q, -1, 7) % 7)
    else:
        rat.add(('z', A0[Nk] % 7)); ratR.add(('z', R1[Nk] % 7))
print(f"K ≤ {KMAX}: |A0(7)| / (p(n)/49) mod 7 ∈ {sorted(map(str, rat))}; |R1(7)| / (p(n)/49) mod 7 ∈ {sorted(map(str, ratR))}")
