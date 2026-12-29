# Verifica indipendente V13 — invarianti dei 25-nuclei (riga 11, Teorema W₂), 14/12/2026

Scrivi il codice da zero (Python, `python3`), in `scripts/k27_indipendente/`, e metti
l'esito in `k27_indipendente/USCITA.txt`. Non leggere `scripts/k27/`, `scripts/k23/` né le note del ramo F prima di aver
finito.

## Definizioni
- t-nucleo e t-quoziente di λ: definizione standard con l'abaco a t fili (James–Kerber 2.7).
- Per λ ⊢ n sia γ = γ(λ) il suo **25-nucleo**. Sia κ il 5-nucleo di γ e (κ_0, …, κ_4) il 5-quoziente di γ
  (ogni κ_r è un 5-nucleo, perché γ è un 25-nucleo). Poni s_r = |κ_r| e S = s_0 + … + s_4, quindi |γ| = |κ| + 5S.
- Invarianti di λ: **M(λ)** = multinsieme {s_0 mod 5, …, s_4 mod 5}; **S25(λ)** = S mod 25.
- Fibra di un invariante I su P_n: {λ ⊢ n : I(λ) = valore}.

## Che cosa verificare
1. Per n ≤ 30 per enumerazione diretta (calcolando davvero 25-nucleo, 5-nucleo e 5-quoziente con l'abaco): le
   taglie di tutte le fibre di M e di S25. Poi con un metodo di conteggio a tua scelta che regga n = 124 (per
   esempio funzioni generatrici che costruisci e controlli tu sul punto 1), le stesse fibre per
   n = 99, 124, 224, 249, 349, 374.
2. Per ogni n del punto 1: il numero di fibre di M e di S25 la cui taglia **non** è multipla di 125; controlla che
   la somma delle fibre sia p(n).
3. Riporta i valori mod 125 delle fibre di M con valore {0,0,0,0,1} e {0,0,0,0,0}, e delle fibre S25 = 0 e S25 = 2,
   per n = 99 e 124.
4. Solo sui 25-nuclei di N (non sulle partizioni): per N = 125j + 124, j = 0 … 10, il numero di fibre di M non
   multiple di 125.

Riporta i numeri ottenuti, senza interpretarli.
