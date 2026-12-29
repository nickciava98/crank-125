# Definizioni per la verifica indipendente — giro 125, taglie minime (12/12/2026 sera)

Questo file è tutto ciò che il verificatore legge. Non leggere il codice in `scripts/k0*`, `k1*`,
né le note dei rami. Riscrivi tutto da zero (Python, C, quello che vuoi) in `scripts/k14_indipendente/`
e riporta i numeri in `k14_indipendente/USCITA.txt`. Usa al massimo 1 core alla volta.

## Oggetti
- p(n) partizioni di n. Una funzione s: X → ℤ/M è *equidistribuita* se le M classi hanno la stessa taglia.
- Principio di valutazione: se D(z) = Σ_r c_r z^r (mod z^M − 1) ha coefficienti costanti, D(g) = 0 per ogni g ≠ 1 con
  g^M = 1 in un anello dove g − 1 è invertibile; un valore non nullo in un campo finito prova la non equidistribuzione.

## Affermazioni da verificare

**V6 (prodotti alla Dyson, taglia 5).** Per e = (e_{−3}, …, e_3) ∈ {−5..5}^7 con Σ e_j = 1 (902 839 vettori), sia
F_e(z, q) = ∏_{k ≥ 1} ∏_{j=−3}^{3} (1 − z^j q^k)^{−e_j} e D_e(z) = [q^N] F_e(z, q) ridotto mod z^25 − 1.
Affermazione: per N = 74, 99, 124 nessun D_e ha i 25 coefficienti uguali (nessuno equidistribuito mod 25);
esattamente 402 vettori e danno D_e equidistribuito mod 5 (coefficienti raccolti per esponente mod 5 uguali), per
ciascuno dei tre N. Controllo: il crank di Dyson e = (0,0,1,−1,1,0,0) è fra i 402.

**V7 (statistiche lineari nei dati di GKS, livello 125, n = 124).** Per λ, l'abaco a 5 fili con B = 5⌈ℓ/5⌉ perle
(B = 5 se ℓ = 0): perle nelle posizioni β_i = λ_i − i + B, i = 1..B (λ_i = 0 per i > ℓ); filo r = β mod 5.
Carichi c_r = (numero di perle sul filo r) − B/5; taglie del 5-quoziente m_r = Σ_k (livello della k-esima perla dal
basso sul filo r − (k − 1)), livello = ⌊β/5⌋. Vale |λ| = |c| + 5 Σ m_r con |c| = (5/2) Σ c_r² + Σ r c_r, e la
corrispondenza λ ↔ (c, 5-quoziente) è una biiezione (5-nucleo e 5-quoziente).
Statistica s_{a,b} = a·c + b·m mod 125, a = (0, a_1, …, a_4) (a è definito modulo (1,…,1) perché Σ c_r = 0),
b ∈ (ℤ/125)^5. Affermazione: a n = 124 nessuna s_{a,b} è equidistribuita mod 125 su P_124.
(Suggerimento, non obbligatorio: la somma Σ_λ ω^{s_{a,b}(λ)} si ottiene dalla funzione generatrice
Σ_c x^{|c|} ω^{a·c} · ∏_r Σ_m p(m) ω^{b_r m} x^{5m}; il filtro a livelli mod 5 → 25 → 125 è esatto.)
Controlli intermedi attesi: a n = 124 le coppie (a mod 25, multinsieme di b mod 25) equidistribuite mod 25 sono
480 000 (tutte con a ≡ 0 mod 5).
