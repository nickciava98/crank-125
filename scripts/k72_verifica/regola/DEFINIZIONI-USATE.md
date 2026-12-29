# Definizioni e convenzioni usate in `crank125_new.py` / `crank125_c.c`

Fonti lette: `article.tex` (righe citate sotto), Garvan, *More cranks and t-cores*, Bull. Austral. Math. Soc. 63
(2001) 379–391 (scansione Cambridge, pp. 380–386). Nessun file di `` (salvo questa cartella) o di
`codice/` è stato letto. GKS 1990 non è stato scaricato: le formule GKS usate (θ_i, crank del nucleo, vettore n)
sono quelle riportate nell'articolo (righe 214–230) e in Garvan 2001 (θ = θ_0, eq. di p. 384).

## Partizione → cella di Garvan (g1, g2), dalla definizione di Garvan 2001

- Cella (i, j) (riga i, colonna j) etichettata `j − i mod 5` (Garvan p. 380). `r_k` = numero di celle con etichetta k
  (p. 381). Calcolo per riga: `r_k += #{c ∈ 1..λ_j : c ≡ j + k (mod 5)}`.
- `c1 = 2r1 − r2 + r3 − 2r4` (3.1); `s = r0 − Σ_i (r_i² − r_i r_{i+1})` (3.6); `c2 = r2 − r3` (3.4).
- Teorema 3.4: se `s ≡ 0` la cella è `(c1, c2)`, altrimenti `(c1, c3)` con c3 della (3.7).
- **Ambiguità 1 (refuso nella (3.7) di Garvan).** La scansione stampa
  `c3 = Σ_j (λ_j − j)[(λ_j − j)/t] − Σ_{i=1}^{t−1} i d_i ( (d_i+1)/2 + [(m − i − 1)/t] )`.
  Con `[(m−i−1)/t]` il Lemma 2.1 (`Σ i|λ̂_i| ≡ c3`) è **falso** su 23 202 delle 28 629 partizioni di n ≤ 30 e
  `c3(κ) ≢ 0` su 285 dei 355 nuclei: il termine viene dalla perla fittizia `μ_{i,k_i} ∈ {−m−1,…,−m−t}`, e
  `[μ_{i,k_i}/t] = [(−m − i − 1)/t]` (si ricava dalla prova a p. 382–383). **Scelta: `[(−m−i−1)/t]`.** Con essa il Lemma 2.1
  vale su tutte le 28 629 partizioni di n ≤ 30 e c3(κ) ≡ 0 su tutti i nuclei, come dice l'articolo (righe 1574–1577).
  Alternativa scartata: la formula come stampata (darebbe una g2 diversa, e non una crank).
- g1 = c1 mod 5, g2 = (c2 oppure c3) mod 5. Controllato: s(λ) = |Q| su ogni partizione calcolata (il C esce se no).

## Abaco, nucleo, quoziente (articolo §Cores and quotients, righe 207–218; Remark righe 1948–1949)

- B = 5⌈ℓ/5⌉ perle (ℓ = numero di parti), perla j (j = 1..B) in posizione `λ_j − j + B`; corridore i = posizione mod 5,
  quindi corridore i ↔ `λ_j − j ≡ i (mod 5)`, che è l'indicizzazione di Garvan (parola W_i, p. 381) e di GKS §2.
- Cariche `c_i = (#perle sul corridore i) − B/5`. Controllato: coincidono con il vettore n = φ2 = (r0−r1, …, r4−r0)
  (Garvan (2.1)) su tutte le partizioni di n ≤ 30, e `|κ| = 5/2‖c‖² + (0,1,2,3,4)·c`.
- `Q_i` = partizione letta sul corridore i (livelli in ordine decrescente meno il numero di perle sotto).
- Crank GKS del nucleo: `4c0 + c1 + c3 + 4c4 mod 5` (riga 216).

## Φ della Proposizione AB (righe 1632–1645) e γ

- γ = θ_i^{-1}, con i tale che crank κ ≡ 3i (righe 219–230 e Remark riga 1949 «the maps θ_i^{-1}»), θ_i trascritte
  dalle righe 223–227. Controllato su 32 805 vettori: Σθ_i = 0, |θ_i(m)| = 5|m|+4, crank θ_i ≡ 3i, γθ_i = id.
- **Ambiguità 2.** La prova della Prop. AB dice «θ onto crank 0 and the 5-cycle» (riga 1640): si potrebbe ruotare κ con
  il 5-ciclo fino a crank 0 e poi applicare θ_0^{-1}. **Scelta: γ = θ_i^{-1} diretta** (come la Remark e la Prop. B,
  riga 1662 «γ the inverse of the maps θ_i»). Cambia κ′ partizione per partizione, non i conteggi.
- 5 ∤ w: `Φ(λ) = (γκ, Q)` ∈ A_b, b = Σ i|Q_i|. 5 | w: `Φ(λ) = (γ²κ, Q)` ∈ B.

## ρ_b (riga 1700)

- `Q'_i = Q_{i+c}` con `c·|Q| ≡ b`: è l'unica direzione che porta Σ i|Q'_i| a 0 (Σ i|Q_{i+c}| = b − c|Q|). Nessuna ambiguità.

## t_125 su A_0 (Teorema C125 righe 1875–1880, paragrafo righe 1760–1766, Remark righe 1951–1953)

- Parti comuni: per ogni taglia s, e(s) = min_i mult_i(s); T ha molteplicità `mult_i(s) − e(s)`. Taglie di T = taglie
  con vettore di molteplicità non costante.
- ≥ 2 taglie in T: σ1 ruota solo il vettore di molteplicità della taglia più piccola di T, poi si riporta la 5-upla al
  rappresentante canonico (Σ i|Q_i| ≡ 0) con la rotazione di ρ_b.
  **Ambiguità 3 (verso di σ1).** **Scelta: `nuovo_i = vecchio_{i−1}`.** L'altro verso cambia T in −T su questo pezzo.
  **Ambiguità 4 (ordine lessicografico).** Gli elementi dell'orbita si confrontano come la 5-upla canonica
  (Q_0, …, Q_4), ogni Q_i come tupla non crescente, ordine delle tuple di Python (prefisso più corto = più piccolo; il
  nucleo κ′ è costante sull'orbita). L'articolo dice solo «lexicographically smallest of the five elements».
  t = −r mod 5 dove σ1^r(x) è il minimo (Remark riga 1953). Il codice verifica che ogni orbita calcolata abbia 5
  elementi distinti e che σ1^5 = id.
- Una sola taglia ν (R_1): m = vettore di molteplicità di ν in T letto sulla 5-upla canonica (min 0, Σ i m_i ≡ 0: il
  codice lo verifica), `t = Q(c(κ′)) + Q(m)`, `Q(x) = Σ i² x_i mod 5` (righe 1767–1770 e 1876–1878), c(κ′) cariche di κ′.

## t_B su B (Prop. B righe 1654–1660, Remark righe 1953–1960)

- Q non costante: `k^{-1} Σ_{i: Q_i = S*} i mod 5`, S* la componente lessicograficamente minima (tuple non crescenti,
  ordine di Python), k la sua molteplicità.
- Q = (R, …, R): f della Remark con c1..c4 cariche di κ″ = γ²κ, d1..d4 cariche del 5-nucleo ρ0 di R (stesso abaco),
  M = K = (n−24)/25 mod 5 ∈ {2,3,4}.

## Uscita

Byte `25·g1 + 5·g2 + T`. Ordine di `enum`: lessicografico inverso (prima parte decrescente, poi ricorsivamente).

## Risultati e cosa è contato / argomentato (16/12/2026)

- n = 74: tutte le 7 089 500 partizioni (`enum74.bin`), 125 classi da 56 716 (`counts74_out`).
- n = 99: tutte le 169 229 875 partizioni, 125 classi da 1 353 839 (`counts99_out`; il .bin non è tenuto, 169 MB).
- Porting: il C coincide con l'implementazione Python di riferimento su 80 000 partizioni casuali di 74, 99, 124, 199 e
  sull'intera enumerazione di 74 (`selftest74_out`). Le due implementazioni sono mie: è un controllo del porting, non
  un controllo indipendente delle convenzioni.
- Pezzi con la mappa vera (`stats74_out`, `stats99_out`, `controllo_pezzi*_out`): in ognuna delle 25 celle, i quattro
  pezzi (A libero, R_1, B non costante, B costante) hanno per ogni valore di T esattamente il conteggio astratto di
  `pezzi.py` (100/100 combinazioni cella × pezzo, a 74 e a 99).

### Controllo Sigma (punto 5)
Sulle partizioni con 5 ∤ w: g2 = Σ i|Q_i| sempre (0 discordanze su 6 301 125 a n=74 e su 146 285 750 a n=99). Invece
g1 = 3·crank κ + 3 **fallisce** su 5 040 900 (n=74) e 117 028 600 (n=99), cioè esattamente l'80%: con la crank della riga
216 (`4n0+n1+n3+4n4`) sulle cariche dell'abaco (= vettore n di Garvan (2.1)) vale l'identità algebrica
`4(r0−r1)+(r1−r2)+(r3−r4)+4(r4−r0) ≡ 2r1−r2+r3−2r4 = c1`, quindi g1 = crank κ (verificato anche su 30 000 partizioni
casuali di 74), e 3·crank+3 = crank solo per crank ≡ 1. Nessuna trasformazione semplice delle cariche (rotazioni,
riflessione, segno, +e_k) rende vera la formula della riga 1599/1611 con la crank della riga 216. Probabilmente
«crank κ» in Prop. Sigma / CR L14-gks è letta nelle coordinate α di GKS §2 (somma 1), che non ho (GKS non letto).
Non cambia nulla per T: la cella si calcola dalla definizione di Garvan.

### n = 199 (K = 7, N = 39, M = 7), `pezzi199_out`
Contato esattamente (interi):
1. p(199) = 3 646 072 432 125, |A_0| = Σ_{5∤w} a5(39−w)·p5(w)/5 = 119 994 580 215, |B| = Σ_u a5(7−u)·p5(5u) =
   25 848 317 070, e 25(|A_0|+|B|) = p(199) (a5 dall'enumerazione dei nuclei per cariche, controllata contro
   E(q^5)^5/E(q); p5 = coefficienti di 1/E(q)^5).
2. R_1(39) enumerato per intero con i pesi p(|π|): |R_1| = 1 328 780, per valore di T 265 756 ciascuno (istogramma di
   Q(m) sulle collane per ogni k, controllato contro (k³+5k)/6).
3. Fondo di B (Q costante) enumerato: 85 coppie (κ″, R), 17 per valore di f.
4. |A libero| = |A_0| − |R_1| = 119 993 251 435 e |B non costante| = 25 848 316 985, entrambi divisibili per 5.
5. Per ogni cella e ogni valore: |A libero|/5 + R_1[v] + |B nc|/5 + B_c[v] = 29 168 579 457 = p(199)/125.

Argomentato, non contato:
- che Φ ∘ ρ_b sia una biiezione di ogni metà 5∤w di cella su A_0 e Φ della metà 5|w su B (Prop. AB/D dell'articolo;
  a 74 e 99 i conteggi per pezzo della mappa vera coincidono con quelli astratti in tutte le 25 celle);
- che σ1 sia libera sulle collane con ≥ 2 taglie (se σ1^r x = x a meno di rotazione c, le altre taglie, non costanti,
  forzano c = 0, poi il vettore della taglia minima, non costante, forza r = 0), quindi ogni orbita ha un elemento per
  valore. Controllo a campione: 1 000 000 di partizioni uniformi di 199 (`campione.py`, seme 20261216), di cui 823 515
  nel pezzo libero di A: ogni orbita calcolata ha 5 elementi distinti e σ1^5 = id (`campione199_stats_out`);
- che la statistica di rotazione su B non costante salga di 1 per rotazione (k^{-1}·(Σ i + k)), quindi |B nc|/5 per valore.
