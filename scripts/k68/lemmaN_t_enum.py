import itertools
def law(t, k):
    c = [0] * t
    def rec(i, rem, a, b, mn):
        if i == t - 1:
            x = rem; mn2 = min(mn, x); a2 = (a + i * x) % t; b2 = (b + i * i * x) % t
            if mn2 == 0 and a2 == 0: c[b2] += 1
            return
        for x in range(rem + 1): rec(i + 1, rem - x, (a + i * x) % t, (b + i * i * x) % t, min(mn, x))
    rec(0, k, 0, 0, 10 ** 9); return c
for t in (7, 11):
    for k in range(t + 1, 2 * t + 3 if t == 7 else t + 4):
        if k % t == 0: continue
        L, L0 = law(t, k), law(t, k % t)
        d = [x - y for x, y in zip(L, L0)]
        print(t, k, "legge - legge(k mod t) costante:", len(set(d)) == 1, d[0])
