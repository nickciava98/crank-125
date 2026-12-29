# k44 — Lemma D25/D125: il tower della decomposizione ai livelli 25 e 125 (riga 2, giro 51)

Solleva il Lemma D2 (k36, solo livello 5) ai livelli 25 e 125. Per una statistica di profondità 2 ℤ/5^a-lineare
sulle coordinate nucleo/quoziente, la somma di caratteri Σ_λ ζ^{s_θ} fattorizza attraverso il **5^a-nucleo**:
Σ_j G_j·W_j, con il twist di taglia del quoziente B_rs → B_rs + 5 b_r (livello 25) e il fattore 5 esplicito
(livello 125). **Relazione col preprint:** il livello 25 (D25) è il coefficiente [x^n] del Lemma F2 (preprint
§5quater.2, stesso twist 5b_r+b_rs) — non è nuovo; il contributo nuovo è **D125** (livello 125, attraverso il
125-nucleo, dove F2 si ferma al livello 25) e la versione t-generica (k45). Dimostrazione in `ramo-F/note.md`
§ riga 2, «Lemma D25 e D125».

- `decomp_tower.py <livello> <n...>` — verifica esatta in ℤ[ζ_{5^a}] (base ciclotomica via Φ_{5^a}) di
  Σ_λ ζ^{s_θ} = Σ_j G_j·W_j contro enumerazione diretta delle partizioni. `<livello>` ∈ {25, 125}.
  ALL OK a n = 26, 29, 49 per entrambi i livelli (4 caratteri casuali per n).
- `w125_groundtruth.py` — **ground truth per il livello 125, j = 1** (RN-001 di adversarial review, accolta). Costruisce via
  abaco inverso iterato partizioni vere di n = 131, 133, 135, 137 con 125-quoziente di taglia 1, ricalcola s_θ da
  `iterated3` e verifica Σ_{|125-quoziente|=1} ζ^{s_θ} = G125(n−125)·W125(1) esatto in ℤ[ζ₁₂₅] (round-trip
  dell'abaco inverso validato): ALL OK. L'esponente nuovo è esercitato su partizioni reali, non solo sulla convoluzione.
- `w125_unit.py` — controllo di consistenza della convoluzione W125 per j = 1, 2, 3 (W125 vs enumerazione delle
  celle del 125-quoziente): ALL OK. Per j ≥ 2 è questa la forma forzata dall'algebra per-cella.
- `f2_link.py` — conferma che D25 = [x^n] del Lemma F2 (preprint), esatto in ℤ[ζ₂₅] a n = 49, 74, 99. ALL OK.

Stato: è la riduzione per il livello t² chiesta dalle note, non la chiusura della riga 2. Al bersaglio n = 124 ogni
λ è già un 125-nucleo (D125 = identità); il guadagno è la forma canonica per l'argomento di simmetria del 5-ciclo di
GKS sul 5^a-nucleo, e i bersagli superiori. Riga 2 resta «in corso».
