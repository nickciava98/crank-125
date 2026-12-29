"""Controllo dell'enunciato di Pi.lemmaA4 dalle definizioni del Lean: sui vettori c con lin = 4 mod 5 e |kappa| = size2/2
fissato, i cinque conteggi per quad mod 5 sono uguali (quindi la somma di zeta^quad e' 0). Controllo negativo: lin = 3."""
import itertools
B = 13  # 5B^2 - 20B > 400: contiene ogni c con |kappa| <= 200
cnt = {}
for c in itertools.product(range(-B, B + 1), repeat=4):
    c1, c2, c3, c4 = c
    s = 5 * ((c1 + c2 + c3 + c4) ** 2 + c1 ** 2 + c2 ** 2 + c3 ** 2 + c4 ** 2) + 2 * (c1 + 2 * c2 + 3 * c3 + 4 * c4)
    k = s // 2
    if k > 200: continue
    r = (c1 + 2 * c2 + 3 * c3 + 4 * c4) % 5
    cnt.setdefault((k, r), [0] * 5)[(c1 + 4 * c2 + 9 * c3 + 16 * c4) % 5] += 1
ok = [k for (k, r), v in cnt.items() if r == 4 and len(set(v)) == 1]
bad = [k for (k, r), v in cnt.items() if r == 4 and len(set(v)) != 1]
neg = [k for (k, r), v in cnt.items() if r == 3 and len(set(v)) != 1]
print(f"|kappa| <= 200, classe 4: {len(ok)} taglie con i cinque conteggi uguali, {len(bad)} discordanze; "
      f"controllo negativo (classe 3): {len(neg)} taglie con conteggi diversi")
