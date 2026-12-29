# Controllo della formula degli scheletri a due finestre di livello 5: 3^(K-2) * sum_g (5g+3)(K-g)
import l05_punto3 as l05
for n in (24, 49, 74, 124):
    K = (n + 1) // 5 - 1
    c = l05.count_by_windows(n, 5)
    S2 = 3 ** (K - 2) * sum((5 * g + 3) * (K - g) for g in range(K))
    print(n, 'parole a 2 finestre', c[2], '= 25 * formula:', c[2] == 25 * S2, '| per g, mod 5:',
          [((5 * g + 3) * (K - g)) % 5 for g in range(min(K, 10))])
