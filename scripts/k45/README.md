# k45 — il tower della decomposizione per t generico (riga 6: estensione a 7^b, 11^c)

Generalizza il Lemma D25/D125 (k44, t=5) a un primo t qualunque. Per una statistica di profondità 2 ℤ/t^a-lineare
sulle coordinate nucleo/quoziente del t-abaco iterato, Σ_λ ζ^{s_θ} = Σ_j G_j·W_j fattorizza attraverso il t^a-nucleo,
con il twist di taglia del quoziente B_rs → B_rs + t·b_r a livello t². La dimostrazione è **uniforme in t** (biiezione
prodotto del t-abaco + identità di taglia |Q_r| = |κ_r| + t·Σ_s|Q_rs|), identica a k44.

- `decomp_tgen.py <t> <n...>` — verifica esatta in ℤ[ζ_{t²}] (base ciclotomica via Φ_{t²}(x)=Σ_i x^{it}) contro
  enumerazione diretta. **t=7 (livello 49): ALL OK a n=24, 30, 49** (n=49 ha j=1, quoziente nontriviale, esercita
  il twist B_rs→B_rs+7b_r); conteggio t-core validato contro ∏(1−q^{tk})^t/∏(1−q^k) per t=5,7 (0 mismatch).
- **t=11 (livello 121)**: stessa dimostrazione uniforme; la verifica numerica è limitata dai tempi (enumerazione
  degli 11-nuclei e aritmetica in ℤ[ζ₁₂₁], 121²-conv per prodotto, su un solo core sotto la contesa del build Lean).
  Rimandata a core liberi — non è un'ostruzione, è il costo.

Stato: riduzione strutturale per il livello t² (riga 6, per 343=7³ e 49, 121). Non chiude la riga 6.
