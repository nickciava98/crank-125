# V19 — verifica indipendente: terza coordinata lineare nelle celle di Garvan (n = 74)

Tutto si legge da questo file. Non aprire altri file del repository (in particolare niente `scripts/k39*`,
`scripts/k56/`, `toolkit/`, `ramo-F/`): la verifica deve essere scritta da zero.

## Oggetti
Sia λ = (λ_1 ≥ … ≥ λ_m > 0) una partizione di n = 74 (p(74) = 7 089 500).

**Vettore r.** r_k = numero di celle (i, j) del diagramma (i riga, j colonna, da 1) con j − i ≡ k (mod 5), k = 0..4.

**Cella di Garvan (Garvan 2001, Thm 3.4), valore (g1, g2) ∈ ℤ/5 × ℤ/5.**
- g1 = 2r_1 − r_2 + r_3 − 2r_4 (mod 5).
- s = r_0 − Σ_{i=0}^{4} (r_i² − r_i r_{i+1}) (indici mod 5).
- se s ≡ 0 (mod 5): g2 = r_2 − r_3 (mod 5);
- altrimenti g2 = c3 (mod 5), con: x_j = λ_j − j per j = 1..m; d_i = #{j : x_j ≡ i (mod 5)}; per i = 0..4,
  D_i = ⌊y/5⌋ dove y è l'unico elemento di {−m−1, −m−2, …, −m−5} con y ≡ i (mod 5);
  c3 = Σ_j x_j·⌊x_j/5⌋ − Σ_{i=1}^{4} i·( d_i(d_i+1)/2 + d_i·D_i ).
  (⌊·⌋ è la parte intera inferiore, anche per i negativi.)

**Abaco (cariche e quoziente).** B = 5·⌈m/5⌉ (B = 5 se m = 0); λ_i = 0 per m < i ≤ B; β_i = λ_i + B − i,
i = 1..B. Il filo r (r = 0..4) contiene le perle β_i ≡ r (mod 5), in posizione ⌊β_i/5⌋. Carica c_r = (numero
di perle sul filo r) − B/5. Se le posizioni sul filo r sono p_1 > p_2 > … > p_k, la taglia del componente r del
5-quoziente è m_r = Σ_{j=1}^{k} (p_j − (k − j)).
Controllo di coerenza: Σ c_r = 0, e |λ| = |nucleo| + 5·Σ m_r.

**Coordinate.** x(λ) = (c_1, c_2, c_3, c_4, m_0, m_1, m_2, m_3, m_4) mod 5 ∈ (ℤ/5)⁹.

**Forme.** Per a ∈ (ℤ/5)⁹ \ {0}, L_a(λ) = a·x(λ) (mod 5). L_a è *globalmente equidistribuita* se le 5 classi
{λ : L_a = j} hanno la stessa taglia; *equidistribuita in ogni cella* se lo è dentro ciascuna delle 25 celle di
Garvan.

## Che cosa verificare (in interi esatti, niente soglie in virgola mobile)
1. Le 25 celle di Garvan a n = 74 hanno tutte 283 580 elementi.
2. Le forme globalmente equidistribuite sono 87 700.
3. Le forme equidistribuite in ogni cella sono 0.
4. Il margine M = min sulle forme globalmente equidistribuite di max sulle celle di (max_j − min_j della taglia
   delle 5 classi) — atteso 1 065.
5. Controllo positivo del metodo: con le stesse routine, a n = 24 (p = 1 575) le celle di Garvan sono 25 da 63
   (Garvan dice equidistribuito su 25n + 24), e la forma g1 come funzione di λ è equidistribuita globalmente.
6. Facoltativo se il tempo lo consente: i punti 1–3 a n = 99 (p(99) = 169 229 875, celle attese da 6 769 195).

Scrivi il codice in `scripts/k56_indipendente/` (C o Python con numpy: `python3`), un comando
per punto, e il riassunto con l'esito di ogni punto (CONFERMATO / NON CONFERMATO con i numeri) in
`scripts/k56_indipendente/USCITA.txt`. Usa al più 2 core (macchina condivisa).
