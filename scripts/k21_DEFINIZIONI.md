# Definizioni per la verifica indipendente — riga 3 a 15 statistiche, n = 124 (RF-006, 12/12/2026 notte)

Questo file è tutto ciò che il verificatore legge. Non leggere il codice in `scripts/k0*`, `k1*`,
né le note dei rami. Scrivi tutto da zero in `scripts/k21_indipendente/` e riporta i numeri in
`k21_indipendente/USCITA.txt`. Usa al più i core disponibili, al massimo 8 GB di RAM e nessun file di dati oltre 1 GB su disco (niente dump delle partizioni).

## Statistiche
Per una partizione λ = (λ_1 ≥ … ≥ λ_ℓ) di n, il vettore S(λ) ∈ ℤ^15:
1. crank di Andrews–Garvan (ω = numero di parti 1; se ω = 0 crank = λ_1, altrimenti crank = #{parti > ω} − ω);
2. ℓ; 3. λ_1; 4. durfee = max{d : λ_d ≥ d}; 5. ω; 6. numero di valori distinti delle parti;
7. BG = Σ_{i dispari, λ_i dispari} 1 − Σ_{i pari, λ_i dispari} 1 (i = 1, 2, …); 8. numero di parti dispari;
9. nlam = Σ_i (i − 1) λ_i; 10. sumsq = Σ_i λ_i²;
11–14. le cariche c_0, c_1, c_2, c_3 del 5-nucleo: abaco con B = 5⌈ℓ/5⌉ perle (B = 5 se ℓ = 0) nelle posizioni
β_i = λ_i − i + B, i = 1..B (λ_i = 0 per i > ℓ); c_r = #{i : β_i ≡ r mod 5} − B/5;
15. ℓ(κ) = numero di parti del 5-nucleo κ di λ (κ = ciò che resta togliendo uncini di bordo di lunghezza 5 finché si può).
Una funzione s: X → ℤ/M è *equidistribuita* se le M classi hanno la stessa taglia. Per a ∈ (ℤ/M)^15, s_a = a·S mod M.

## Affermazione V10 (n = 124, p(124) = 2 841 940 500)
(a) I vettori a ∈ F_5^15 non nulli con s_a equidistribuita mod 5 su P_124 sono, a meno di multipli scalari, 175 rette.
(b) Nessun a ∈ (ℤ/25)^15 dà s_a equidistribuita mod 25 su P_124 (quindi nessuno mod 125).
Controlli utili: la retta del crank (1, 0, …, 0) è fra le 175; a n = 24 i conteggi si possono fare a forza bruta.
Suggerimento, non obbligatorio (verificalo prima di usarlo): sulle partizioni di 124 potrebbero valere relazioni lineari
mod 5 fra le coordinate di S; se u·S è costante mod 5, la somma di caratteri di a + 5u differisce da quella di a per una
radice dell'unità. Uno zero in un campo finito è solo un candidato: confermalo con un conteggio esatto.
