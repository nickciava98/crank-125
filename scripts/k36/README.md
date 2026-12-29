# k36 — Lemma D2: decomposizione nucleo–quoziente di Θ₂ al livello 5 (riga 2, giro 45)

- `decomp_check.py N...` — verifica esatta in ℤ[ω₅] di Σ_λ ω^{s_θ} = Σ_j G_j·W_j su n piccoli (iterated 5-abaco).
  ALL OK a n = 26, 29, 49, 51, 55.
- `count25c.py [R]` — DP sulle cariche d∈ℤ²⁵ (Σd=0) che conta i 25-nuclei per taglia; R=9 basta fino a 124.
- `gf25.py` — conteggio di controllo via ∏(1−q^{25k})²⁵/∏(1−q^k). Coincide con count25c (1575,134150,3184500,37034250,275342375).
- `chargecheck.py` — verifica empirica della formula carica→taglia sui 5-nuclei (zero mismatch).

Stato: D2 è la riduzione (disaccoppia nucleo/quoziente); la chiusura di Θ₂ resta il calcolo di G_j su 2,75·10⁸
25-nuclei + la ricerca bilineare su (A,b,B). Vedi ramo-F/note.md §2 «Lemma D2».

## Calcolo di G_j (passo per la chiusura della riga 2)
`decomp_check.Gval(m, A0, Ar, b, cores5)` calcola G_j(A,b) per un dato core-carattere, convolvendo i 5-nuclei sui
5 runner (è la somma theta sui 25-nuclei di taglia m). Validato dentro `decomp_check` (il totale Σ_j G_j·W_j
coincide esatto con l'enumerazione diretta). La chiusura di Θ₂ richiede la ricerca su 5²⁹ core-caratteri: serve un
argomento di simmetria (azione libera alla GKS sui 25-nuclei che annulli G_j fuori da un sottospazio) — non è
un'enumerazione diretta. Vedi ramo-F/note.md §2 «Lemma D2», ultimo capoverso.
