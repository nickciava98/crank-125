# Verifica indipendente V12 — fibre del t-peso (Teorema W), 13/12/2026

Scrivi il codice da zero (Python, `python3`), in `scripts/k23_indipendente/`, e metti
l'esito in `k23_indipendente/USCITA.txt`. Non leggere `scripts/k23/` né le note del ramo F prima di aver finito.

## Definizioni
- t-nucleo di λ: quello che resta togliendo t-uncini finché si può; t-quoziente: la t-upla (Q_0, …, Q_{t−1}) dei fili
  dell'abaco (definizione standard, James–Kerber 2.7). Il **t-peso** è w(λ) = Σ_i |Q_i| = (|λ| − |nucleo|)/t.
- a_t(m) = numero di t-nuclei di m; r_t(m) = numero di t-uple di partizioni di taglia totale m.
- Fibra F_m(n) = {λ ⊢ n : w(λ) = m}.

## Che cosa verificare
1. Per t = 5 e n ≤ 30, per enumerazione diretta delle partizioni (calcolando davvero nucleo e quoziente, non con la
   formula), che |F_m(n)| = a_5(n − 5m)·r_5(m) per ogni m. Lo stesso per t = 7, n ≤ 25.
2. Con una formula a tua scelta per a_t e r_t (indipendente: per esempio enumerazione dei t-nuclei con l'abaco, o
   la funzione generatrice (q^t;q^t)^t/(q;q) per a_t, purché controllata al punto 1), per ognuno dei casi
   (t, modulo M, n) qui sotto, il numero di m con |F_m(n)| ≢ 0 (mod M), e quello con |F_m(n)| ≢ 0 (mod t²):
   - t = 5, M = 25: n = 24, 49, 74, 99;
   - t = 5, M = 125: n = 74, 99, 124, 224, 249, 349, 374;
   - t = 5, M = 625: n = 599, 1224; t = 5, M = 3125: n = 2474;
   - t = 7, M = 49: n = 47, 96, 145; t = 7, M = 343: n = 2301;
   - t = 11, M = 121: n = 116, 237; t = 11, M = 1331: n = 721.
   Controlla anche Σ_m |F_m(n)| = p(n) e p(n) ≡ 0 (mod M).
3. Riporta i valori |F_m(n)| mod 125 per n = 99 e n = 124 (t = 5), m = 0 … n/5.
4. Per T = 25 (25-nucleo e 25-quoziente), n = 74, 99, 124, 224, 249, 374: le fibre del 25-peso modulo 125.

Riporta i numeri ottenuti, senza interpretarli.
