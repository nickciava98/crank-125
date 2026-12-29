# Definizioni per la verifica indipendente — giro 125 (12/12/2026)

Questo file è tutto ciò che il verificatore legge. Non leggere il codice in `scripts/k0*`, `k1*`.
Riscrivi tutto da zero (Python, C, quello che vuoi) e riporta i numeri.

## Oggetti
- p(n) partizioni di n; F(m) Fibonacci con F(1) = F(2) = 1; c(n) = F(n+1) − p(n).
- W_n: parole nell'alfabeto {1, 2} con somma delle lettere n (|W_n| = F(n+1)). Una parola si scrive
  1^{a} 2 1^{t_1} 2 1^{t_2} ⋯ 2 1^{t_r}; è *ordinata* se t_1 ≤ t_2 ≤ ⋯ ≤ t_r (le ordinate sono p(n), in biiezione con le
  partizioni). E_n = W_n meno le ordinate, |E_n| = c(n).
- Una statistica s: X → ℤ/M è *equidistribuita* se le M classi s^{-1}(r) hanno la stessa taglia.

## Affermazioni da verificare

**V1 (bersaglio).** Fra i residui r mod 125: 125 | p(125k + r) per ogni 125k + r ≤ 60 000 solo per r ∈ {74, 99, 124};
125 | c(125k + r) per ogni 125k + r ≤ 60 000 solo per r = 124.

**V2 (famiglia di forma, n = 124).** Per una partizione λ = (λ_1 ≥ … ≥ λ_ℓ) di n:
ℓ = numero di parti; λ_1 = parte massima; crank di Andrews–Garvan (ω = numero di parti 1; se ω = 0 crank = λ_1,
altrimenti crank = #{parti > ω} − ω); durfee = max{d : λ_d ≥ d}; ω; distinct = numero di valori distinti delle parti;
BG = Σ_{i dispari, λ_i dispari} 1 − Σ_{i pari, λ_i dispari} 1 (indici i = 1, 2, …); odd = numero di parti dispari;
nlam = Σ_i (i − 1) λ_i; sumsq = Σ_i λ_i². Sia X = (crank, ℓ, λ_1, durfee, ω, distinct, BG, odd, nlam, sumsq).
Affermazioni, a n = 124 (p(124) = 2 841 940 500):
(a) i vettori a ∈ F_5^10 non nulli con a·X equidistribuita mod 5 sono, a meno di multipli scalari, esattamente 7
    rette: nlam + 2 sumsq; BG + nlam + 2 sumsq; BG + 2 nlam + 4 sumsq; BG + 3 nlam + sumsq;
    BG + 4 nlam + 3 sumsq; ℓ + 4 λ_1 (cioè −rank); crank;
(b) nessun a ∈ (ℤ/25)^10 dà a·X equidistribuita mod 25 (quindi nessuno mod 125).
(Le stesse (a) valgono anche a n = 24 e 49 con 9 e 7 rette.)

**V3 (prodotti alla Dyson).** Per e = (e_{−3}, …, e_3) ∈ {−3..3}^7 con Σ e_j = 1, sia
F_e(z, q) = ∏_{k ≥ 1} ∏_{j=−3}^{3} (1 − z^j q^k)^{−e_j} e D_e(z) = [q^N] F_e(z, q). Affermazione: per N = 124, 99, 74 e per
ogni e (59 710 vettori), la sequenza dei coefficienti di D_e raccolti per esponente mod 25 NON è costante
(cioè D_e non è equidistribuita mod 25). Per N = 124, esattamente 146 vettori e danno D_e equidistribuita mod 5
(controllo utile: c'è il crank di Dyson e = (0,0,1,−1,1,0,0)).

**V4 (automi, n = 124).** Automa: stati 0..s−1, stato iniziale 0, δ: stati × {1, 2} → stati; pesi a(q, x) ∈ ℤ/125
e pesi finali f(q) ∈ ℤ/125. Su una parola w la statistica è la somma dei pesi delle transizioni lette più f(stato
finale), mod 125. Affermazione: per s ≤ 2 (ogni δ, ogni a, f) nessuna di queste statistiche è equidistribuita mod 5
su E_124 (dunque nemmeno mod 125). Controllo: a n = 9 ci sono soluzioni mod 5 (per s = 2, δ = [[1,1],[1,0]], 500
coppie (a, f)).

**V5 (statistiche lineari nei dati di GKS, n = 24 e 124).** Per λ, l'abaco a 5 fili con B = 5⌈ℓ/5⌉ perle
(B = 5 se ℓ = 0): perle nelle posizioni β_i = λ_i − i + B, i = 1..B (λ_i = 0 per i > ℓ); filo r = β mod 5.
Carichi c_r = (numero di perle sul filo r) − B/5; taglie del 5-quoziente m_r = Σ_k (livello della k-esima perla dal
basso sul filo r − (k − 1)), livello = ⌊β/5⌋. Vale |λ| = |c| + 5 Σ m_r con |c| = (5/2) Σ c_r² + Σ r c_r.
Statistica s_{a,b} = a·c + b·m mod M. Affermazioni (a = (0, a_1..a_4), b qualunque):
(a) a n = 24 e a n = 124, le coppie (a mod 5, multinsieme di b mod 5) con s equidistribuita mod 5 sono 2860;
(b) le coppie (a mod 25, multinsieme di b mod 25) con s equidistribuita mod 25 sono 480 000, e in tutte a ≡ 0 mod 5.
