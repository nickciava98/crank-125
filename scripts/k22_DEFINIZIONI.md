# Definizioni per la verifica indipendente V11 (giro 125, 13/12/2026)

Questo file è tutto ciò che il verificatore legge. Non leggere `toolkit/`, `scripts/k*`
né le note dei rami. Scrivi tutto da zero in `scripts/k22_indipendente/` e riporta i numeri in
`k22_indipendente/USCITA.txt`. Usa al più 2 core, 4 GB di RAM, nessun file oltre 100 MB.

## Definizioni
- Partizione λ = (λ_1 ≥ … ≥ λ_ℓ > 0). r-vettore per t: r_k(λ) = #{celle (i, j), 1 ≤ j ≤ λ_i, con j − i ≡ k (mod t)},
  k = 0..t−1.
- λ è un t-nucleo se nessuna lunghezza di uncino è multipla di t. Il t-nucleo di λ si ottiene togliendo uncini di
  bordo di lunghezza t finché si può. Il t-quoziente: abaco con B perle (B multiplo di t, B ≥ ℓ), posizioni
  β_i = λ_i − i + B (λ_i = 0 per i > ℓ), filo di β = β mod t; |λ| = |nucleo| + t·Σ_i |Q_i|.
- s(λ) = r_0 − Σ_{i=0}^{t−1} (r_i² − r_i r_{i+1}) (indici mod t) — Garvan 2001 (3.6); vale s(λ) = Σ|Q_i|.
- Crank di Garvan 2001 Thm 3.4 per t = 5, valori in ℤ5×ℤ5: c1 = 2r1 − r2 + r3 − 2r4 (mod 5); se s(λ) ≡ 0 (mod 5),
  c = (c1, r2 − r3); altrimenti c = (c1, Σ_i i·|Q_i| mod 5), con Q_i il quoziente sul filo i dell'abaco qui sopra.

## Affermazioni da verificare
(a) n = 124: le 25 classi di c su P_124 hanno tutte 113 677 620 elementi (p(124) = 2 841 940 500). Suggerimento: non
    enumerare; usa nucleo × quoziente, contando le t-uple di partizioni con i loro conteggi p(m_i).
(b) I 5-nuclei di 124 sono 125; i loro r-vettori ridotti mod 5 prendono 85 valori distinti. Per 249: 125 nuclei, 80
    valori. Per 374: 250 nuclei, 110 valori.
(c) Con t = 5, n = 124, i tratti T_j = {λ ⊢ 124 : s(λ) ≡ j mod 5} hanno taglie 431 568 500, 480 797 375, 560 826 750,
    571 039 875, 797 708 000 (j = 0..4), tutte multiple di 125.
(d) t = 11: le forme u ∈ F_11^11 tali che u·r(κ) mod 11 è equidistribuita sugli 11-nuclei di 6, di 17 e di 28 (ogni
    nucleo κ di taglia n − 11s pesato col numero di 11-uple di partizioni di taglia totale s) sono, a meno di
    multipli scalari e di aggiunta di multipli di (1, …, 1), una sola: quella di GKS 1990 Prop. 1,
    (0, −6, −4, −2, −2, −1, 1, 2, 2, 4, 6).
Per ciascuna scrivi CONFERMATA o SMENTITA, con i numeri che hai trovato e il metodo.
