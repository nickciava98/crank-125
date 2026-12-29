# V21 — verifica indipendente del metodo CC e del Teorema G per 343 al livello 49

Leggi solo questo file e i due file di campioni qui accanto. Non aprire `scripts/k58/`, `scripts/k32/`, `toolkit/`,
`ramo-F/`, `preprint/`, `pubblicazione/`. Scrivi il codice da zero.

## Definizioni
- t = 7, n = 2301 (24n ≡ 1 mod 7⁴; si sa che 7³ | p(n)).
- Abaco di λ ⊢ n con B perle, B multiplo di 7 e B ≥ ℓ(λ): β_i = λ_i + B − i (i = 1..B), filo r = {β ≡ r (mod 7)}.
  Carica del filo r: c_r = (#perle sul filo r) − B/7, quindi Σ c_r = 0 (non dipende da B, purché multiplo di 7).
  Taglia del componente r del 7-quoziente: se le posizioni ⌊β/7⌋ sul filo sono p_1 > … > p_k, m_r = Σ_j (p_j − (k − j)).
  Il 7-nucleo κ ha le stesse cariche e |κ| = (7/2) Σ c_r² + Σ_r r·c_r; |λ| = |κ| + 7 Σ_r m_r. La corrispondenza
  λ ↔ (c, (λ_0, …, λ_6)) è biiettiva (c ∈ ℤ⁷, Σc = 0, componenti partizioni qualunque).
- Statistica: per a = (0, a_1, …, a_6) ∈ (ℤ/49)⁷ e b ∈ (ℤ/49)⁷, s(λ) = Σ_r a_r c_r + Σ_r b_r m_r (mod 49).
- Sollevamenti: a = a⁰ + 7α, b = b⁰ + 7β con 0 ≤ a⁰_r, b⁰_r < 7; s⁰ = a⁰·c + b⁰·m (intero), s′ = α·c + β·m.
  Per v ∈ {0..6}: X_v = {λ : s⁰ ≡ v (mod 7)}, e(λ) = ⌊(s⁰ mod 49)/7⌋.
  L_v = Σ_{λ∈X_v} (e + s′) mod 7 e Q_v = Σ_{λ∈X_v} (e + s′)² mod 7.
- Nei file dei campioni: a⁰ e α sono dati come (a_1..a_6) (a_0 = 0), b⁰ è ordinato e β_i va con la posizione i di b⁰.

## Enunciati da verificare
(1) **Lemma CC.** Se 7³ | p(n) e s è equidistribuita mod 49 su P_n, allora L_v ≡ Q_v ≡ 0 (mod 7) per ogni v.
    Prova proposta: su X_v, s mod 49 = v + 7·((e + s′) mod 7); quindi #{λ ∈ X_v : e + s′ ≡ u} = N_{v+7u} = p(n)/49 ≡ 0
    (mod 7), e Σ_{X_v}(e + s′)^k ≡ Σ_u u^k N_{v+7u} ≡ 0 per k = 1, 2. Controlla la prova riga per riga.
(2) **Valori dei campioni esclusi** (`campioni_esclusi.txt`, 30 righe): per ogni riga, i 7 valori L_v e i 7 valori Q_v
    sono quelli scritti. Almeno un Q_v ≠ 0 in ogni riga, quindi (per (1)) quella statistica non è equidistribuita mod 49.
(3) **Conteggi esatti.** Per ogni riga dei due file di campioni, la statistica s **non** è equidistribuita mod 49 su P_2301:
    calcola i 49 conteggi N_w = #{λ ⊢ 2301 : s(λ) ≡ w (mod 49)} esatti (interi grandi: p(2301) ≈ 10⁴⁷) e mostra che non
    sono tutti uguali; per le righe di `campioni_esclusi.txt` controlla anche che N_w mod 7 non sia sempre 0, e ricava
    L_v e Q_v dai conteggi (devono coincidere con (2)).
    Suggerimento (ricavalo e controllalo tu): N_w = Σ_j Σ_{r + r′ ≡ w} A_j(r)·B_j(r′), con A_j(r) il numero di 7-nuclei di
    taglia n − 7j con a·c ≡ r (mod 49) e B_j(r′) il numero di 7-uple di partizioni di taglie m con Σm = j e b·m ≡ r′.
    I 7-nuclei di taglia ≤ 2301 sono circa 8·10⁷: enumerali in C sulle cariche.
(4) **Controllo sul caso noto** (t = 5, n = 124, 125 | p(124)), stesse definizioni con 5 al posto di 7. Queste quattro
    statistiche (a dato come (a_1..a_4) mod 25, a_0 = 0; b come multinsieme mod 25, i fili del quoziente sono
    intercambiabili) dovrebbero essere equidistribuite mod 25 su P_124:
    a = (20, 20, 0, 10), b = {5, 8, 14, 14, 22};  a = (5, 15, 5, 0), b = {1, 11, 17, 23, 23};
    a = (10, 10, 0, 5), b = {7, 10, 17, 18, 21};  a = (15, 20, 15, 0), b = {2, 7, 14, 16, 16}.
    Controlla l'equidistribuzione con i 25 conteggi esatti, e che L_v ≡ Q_v ≡ 0 (mod 5) per ciascuna (con a⁰, b⁰ le
    riduzioni mod 5 e α, β le cifre successive). Poi prendi 4 sollevamenti casuali delle stesse (a⁰, b⁰) e riporta
    conteggi, L_v, Q_v: dove Q_v ≠ 0 i conteggi non devono essere uniformi.
(5) **Riduzione per simmetria** (lettura critica): per k ∈ (ℤ/49)^*, Σ_λ ζ^{k s(λ)} è il coniugato di Galois di
    Σ_λ ζ^{s(λ)} (ζ radice 49-esima primitiva); k = 1 + 7h manda a⁰ + 7α in a⁰ + 7(α + h a⁰) (mod 49). Se ne deduce che
    basta provare i sollevamenti con α_{i0} = 0 per un i0 con a⁰_{i0} ≠ 0, e una sola coppia (a⁰, b⁰) per ogni orbita
    sotto la moltiplicazione per k ∈ {1..6}. Regge?

## Che cosa fare
Codice in `scripts/k58_indipendente/`, `python3` (numpy) o C; al più 2 core; tempo totale ≤ 90 minuti di
calcolo. Esito per punto (CONFERMATO / NON CONFERMATO con i numeri, e le obiezioni) in
`scripts/k58_indipendente/USCITA.txt`.
