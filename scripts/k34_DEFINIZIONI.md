# Verifica indipendente V15 — certificato delle celle (giro 43, 14/12/2026)

Definizioni autosufficienti. Non leggere `scripts/k34/` né `toolkit/`: scrivi il codice da zero in
`scripts/k34_indipendente/` e metti l'esito in `scripts/k34_indipendente/USCITA.txt`.

## Oggetti
- P_n: le partizioni di n. Per λ ∈ P_n: λ₁ = parte massima, ℓ = numero di parti, ω = numero di parti uguali a 1,
  g = numero di parti strettamente maggiori di ω (per ω = 0 è ℓ), flag = 1 se ω = 0, altrimenti 0.
- Cella di forma: K_F(λ) = (flag, λ₁ mod 5, ℓ mod 5, ω mod 5, g mod 5).
- 5-nucleo e 5-quoziente (abaco a 5 fili, GKS 1990): κ(λ) il 5-nucleo, s = (n − |κ|)/5 la taglia del quoziente,
  Q_0..Q_4 i componenti con m_i = |Q_i| (fili numerati come β mod 5, β_i = λ_i − i + B, B = 5⌈ℓ/5⌉ perle;
  w = Σ i·m_i è invariante per la scelta di B multiplo di 5 solo a meno di una rotazione: usa B = 5⌈ℓ/5⌉, B = 5 se λ
  è vuota).
- r-vettore del nucleo (GKS §4): r_k = numero di celle (i, j) di κ (1-based) con j − i ≡ k (mod 5), k = 0..4.
- Cella rw: K_rw(λ) = (s mod 5, r(κ) mod 5 (cinque componenti), w mod 5).

## Da verificare
1. A n = 124: la legge di K_F (numero di partizioni per cella). Controlla: 650 celle non vuote, somma p(124) =
   2 841 940 500; la cella più grande è (0, 1, 1, 1, 0) con 14 859 669 partizioni.
2. Con t = p(124)/125 = 22 735 524: il numero t − 14 859 669 = 7 875 855 **non** è somma delle taglie di un insieme
   di celle diverse da (0, 1, 1, 1, 0) (fai un subset-sum esatto su tutte le altre 649 celle, senza usare
   l'argomento «al più 4»).
3. Lo stesso a n = 224 (p(224) = 29 454 549 941 750): la cella (0, 1, 1, 1, 0) ha 130 277 865 280 partizioni e
   t − |c| non è somma di altre celle (qui il subset-sum diretto è troppo grande: usa che ogni altra cella ha almeno
   m partizioni, quindi al più ⌊(t − |c|)/m⌋ celle; verifica il valore di m e fai il controllo esaustivo).
4. A n = 124: la legge di K_rw; la cella più grande ha 26 998 573 partizioni (> t).
5. Controllo negativo: con 5 classi (t = p(124)/5) il test del punto 2 su ogni cella non dà certificati (rank e crank
   di Andrews–Garvan mod 5 sono funzioni di K_F).

Le leggi si possono ottenere enumerando (p(124) ≈ 2,8·10⁹: serve C o una programmazione dinamica) o in un altro modo
tuo; dichiara quale. Scrivi in USCITA.txt, per ogni punto: CONFERMATO / NON CONFERMATO con i numeri.
