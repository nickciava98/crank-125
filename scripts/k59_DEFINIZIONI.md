# k59 — definizioni per la verifica indipendente V22 (giro 58, 16/12/2026)

Leggi solo questo file. Non aprire `scripts/k59/`, `scripts/k58/`, `scripts/k32/`, `toolkit/` né `ramo-F/note.md`: il codice
lo scrivi tu, da zero. Python: `python3` (numpy disponibile), compilatore `cc`. Scrivi tutto in
`scripts/k59_indipendente/` e alla fine `scripts/k59_indipendente/USCITA.txt` con l'esito punto per punto.

## Oggetti
- t = 11, n = 116. p(116) = 1 188 908 248, divisibile per 121.
- Per una partizione λ ⊢ n: il suo **t-nucleo** κ (si tolgono t-uncini finché si può) e il **t-quoziente**
  (Q_0, …, Q_{t−1}), con |λ| = |κ| + t·Σ|Q_i|. Usa la convenzione dell'abaco con t fili e cariche: le perle della
  sequenza delle posizioni λ_i − i (i = 1, 2, …) messe sul filo i mod t; il **vettore delle cariche** c = (c_0, …, c_{t−1})
  del nucleo è lo spostamento delle perle sul filo k rispetto al vuoto (Σ c_k = 0), e
  |κ| = (t/2)·Σ c_k² + Σ k·c_k. m_k = |Q_k| è la taglia del componente del quoziente sul filo k.
  (Le convenzioni di numerazione dei fili cambiano c per una permutazione: va bene qualunque convenzione, purché
  usata in modo coerente; i conteggi totali qui sotto non dipendono dalla convenzione.)
- **Statistica**: per a = (a_0, …, a_{10}) ∈ F_11^11 con a_0 = 0 e b = (b_0, …, b_{10}) ∈ F_11^11,
  s(λ) = Σ_k a_k c_k + Σ_k b_k m_k (mod 11). Poiché i componenti del quoziente entrano solo con le loro taglie, conta
  solo il **multinsieme** {b_k} accoppiato ai fili; nel conteggio qui sotto b si prende come multinsieme di 11 valori
  di F_11 assegnati ai fili in un ordine fisso qualunque (C(21, 11) = 352 716 multinsiemi). Attenzione: questa
  semplificazione vale perché Σ_λ ω^{s} si fattorizza in (nucleo) × (quoziente) e la parte quoziente
  Π_k P(ω^{b_k} y) è simmetrica nei b_k.
- **Equidistribuita**: s prende ogni valore di F_11 esattamente p(116)/11 volte su P_116. Equivale a
  V(a, b) := Σ_λ ω^{s(λ)} = 0 in ℤ[ω], ω = e^{2πi/11} (basta k = 1 per Galois).

## Affermazioni da verificare
1. *Fattorizzazione.* V(a, b) = Σ_{j=0}^{10} T_a(j)·W_b(j), con T_a(j) = Σ_{nuclei κ, |κ| = 116 − 11j} ω^{a·c(κ)} e
   W_b(j) = [y^j] Π_k P(ω^{b_k} y), P(y) = Σ p(m) y^m. Controllala sul serio almeno su t = 5, n = 24 e t = 7, n = 47
   per enumerazione delle partizioni (tutti gli a, alcuni b).
2. *Simmetrie (dimostrabili, da controllare numericamente su t = 11).* (i) T_{a+u(1,…,1)} = T_a; (ii) con
   ι = (0, 1, …, 10), T_{a+uι}(j) = ω^{6u}·T_a(j) per ogni j (perché ι·c ≡ |κ| ≡ 116 ≡ 6 mod 11);
   (iii) coniugio: T_a = T_{−rev(a)}, rev(a)_k = a_{10−k}; (iv) Galois: V(ka, kb) = σ_k(V(a, b)).
3. *Conteggio (certificato computazionale da confermare).* Il numero di coppie (a, b), a ∈ F_11^11 con a_0 = 0
   (11^10 forme) e b multinsieme, con V(a, b) = 0 è **N_ZERO** (valore riportato in fondo a questo file quando il run
   è finito). Non serve rifarlo tutto: (a) prendi 3 000 forme a a caso (seme dichiarato) più le forme elencate in
   fondo, e per ciascuna trova *tutti* i b con V(a, b) = 0, calcolando T_a direttamente dai nuclei che enumeri tu e
   W_b dalla funzione generatrice; confronta con l'elenco degli zeri dato in fondo (stessi b per le stesse a, nessuno in
   più, nessuno in meno); (b) per almeno 3 coppie zero dell'elenco verifica l'equidistribuzione **contando
   direttamente** le partizioni di 116 (1,19·10⁹: un programma C che le enumera e calcola nucleo, cariche e taglie del
   quoziente), con le 11 classi uguali a 108 082 568.
4. *Controlli noti (stessa definizione).* t = 5, n = 124: 2 860 coppie zero (a ∈ F_5^5, a_0 = 0; multinsiemi di 5
   valori); t = 7, n = 2301 (o n = 96, più economico): 79 548.

Usa primi P ≡ 1 (mod 11) per calcolare in F_P: un valore non nullo in F_P prova V ≠ 0; uno zero va confermato in un
secondo primo e poi in modo esatto (conteggi interi delle classi o aritmetica in ℤ[ω]).
