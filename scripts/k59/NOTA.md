# k59 — Teorema G per 121, livello 11 (giro 58, 16/12/2026)

Statistiche s = a·c + b·m (c cariche dell'11-nucleo, a_0 = 0; m taglie dei componenti dell'11-quoziente) su P_116,
121 | p(116) = 1 188 908 248. V(a, b) = Σ_{j=0}^{10} T_a(j) W_b(j), T_a(j) = Σ_{|κ| = 116−11j} ω^{a·c},
W_b(j) = [y^j] Π_k P(ω^{b_k} y); s equidistribuita mod 11 ⟺ V(a, b) = 0.

**Riduzioni (dimostrate).**
1. *Fasi.* Σc = 0, quindi T_{a+u·1} = T_a; ι = (0, 1, …, 10): ι·c ≡ |κ| ≡ 116 ≡ 6 (mod 11) su ogni nucleo in gioco
   (|κ| = (11/2)Σc² + ι·c e Σc² è pari), quindi T_{a+uι} = ω^{6u} T_a. Forma normale a_0 = a_1 = 0: 11⁹ forme.
2. *Galois.* V(ka, kb) = σ_k V(a, b): si tengono le a con la prima coordinata non nulla uguale a 1
   ((11⁹ − 1)/10 + 1 = 235 794 770 forme).
3. *Coniugio.* c′_k = −c_{10−k} conserva la taglia ((t/2)Σc² invariato, Σ k c′_k = Σ k c_k perché Σc = 0), quindi
   T_a = T_{−rev a}; sulle forme normali è un'involuzione a ↦ a*, e Z(a*) = k·Z(a) per un'unità k. Si provano solo le a
   con codice(a) ≤ codice(a*), peso 2 se a* ≠ a.
Al livello 121 la fase ι **non** è più una simmetria (ι·c ≡ |κ| solo mod 11): `cc/mk_surv.py` rimette le 11 forme
a + uι per ogni a con zeri.

**Calcolo (`g11.py`, nucleo C `pk3.c`).** 1 331 fette (a_8, a_9, a_10); in ogni fetta T_a per DFT sulle 6 coordinate
libere in due primi piccoli q₁ = 16 369, q₂ = 16 193 (≡ 1 mod 11, 11·q² < 2³²); il nucleo prova tutte le coppie con il
test di divisibilità di Granlund–Montgomery (x ≡ 0 mod q ⟺ x·q⁻¹ mod 2³² ≤ ⌊(2³²−1)/q⌋); ogni colpo è ricontrollato in
P₁ = 2 097 041, P₂ = 2 096 909 con T_a ricalcolato dai nuclei. Un valore non nullo in un primo prova V ≠ 0.

**Controlli (`ctrl_out`).** Due pipeline (`gt1.py` + `pairs_small.py`, classi proiettive; `g11.py` a flusso) contro i
valori noti e fra loro: t = 5, n = 124 e 74: 2 860; t = 7, n = 2301 e 96: 79 548 (come k06 e k32); t = 5, n = 54: 2 620;
t = 7, n = 75: 72 072 (pk3 a K = 11); t = 7, n = 47: 79 590. `bench_pk.py`: pk, pk2, pk3 trovano gli stessi zeri piantati.
Nuclei: `cores_dump` contro la funzione generatrice ∏(1−q^{11k})^{11}/(1−q^k) a ogni taglia 116 − 11j (449 196 in tutto).

**Filtro CC al livello 121 (`cc/`).** `cc_lift.py` di k58 con una sola modifica: l'ipotesi t³ | p(n) non serve, perché
Σ_u u^k ≡ 0 (mod t) per 1 ≤ k ≤ t − 2, quindi le condizioni k = 1, 2 valgono appena le t² classi sono uguali
(p(116)/121 ≡ 4 mod 11). Controllo positivo con la riduzione nuova a t = 5, n = 124 (`cc/cmp_k58.py`): 33 orbite superstiti,
le stesse del run k58.

**Esito del livello 11 (run del giro 58, aggregato nel giro 64, `agg_11_116_out`).** 1 331 fette su 1 331, 118 228 232 forme
a provate (Galois-normali, pesate 235 021 644; le 4 fette di un run precedente, senza zeri, non hanno il campo dei pesi),
157 402 colpi del nucleo, ricontrollati in quattro primi: **una sola forma a ha zeri**, a = (0, 0, 1, 3, 5, 2, 0, 4, 8, 2, 8),
ed è *universale* (a·c equidistribuita mod 11 sugli 11-nuclei di ogni taglia 116 − 11j, la forma di GKS per 11), con
**tutti** i 352 716 multinsiemi b. Espanse per fase e Galois: 38 798 760 coppie (a mod 11 con a₀ = 0, multinsieme b).
`agg.py` corretto per leggere le 4 fette vecchie (prima si fermava con KeyError).
