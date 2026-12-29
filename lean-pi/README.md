# lean-pi — il Teorema Π e la Proposizione Δ in Lean (riga 7, giro 73, 17/12/2026)

Progetto separato (stessa mathlib v4.36.0 di `lean/` e `lean-l15/`, `packagesDir` condiviso). Formalizza la parte
di reticolo della seconda prova del passo analitico di C125 (`scripts/k81/README.md`, Teorema Π; `scripts/k79/README.md`,
Proposizione Δ).

## Che cosa è dimostrato
- `Pi.theta_delta_zero` (`Pi/Reduce.lean`): se il certificato di un'identità passa `certOK`, allora
  θ_N(δ) = Σ_{Q(y)=N} δ(y) = 0 per **ogni** N, con Q = y₁² + y₂² + y₃² + 5y₄² e δ = φ_L − ε φ_R.
  Ingredienti, tutti dimostrati: θ_N invariante per i 96 elementi di G (`theta_act`), θ(a + 20L) = θ(s a + 20L) per la
  riflessione in n = (1,1,1,1) (`theta_ind_refl`), media su G (`theta_H`), periodicità 80ℤ⁴ e riduzione di ogni y al
  dominio D = {0 ≤ a ≤ b ≤ c ≤ 40, 0 ≤ d ≤ 40} (`reach`), controllo finito su D (`checkD_spec`).
- `Pi.pi_all` (`Pi/Main.lean`): le otto identità θ_N(φ_L) = ε θ_N(φ_R), per ogni N (otto `native_decide`, uno per
  certificato, `Pi/Cert*.lean`).
- `Pi.cores_eq_theta` (`Pi/Delta.lean`), **Proposizione Δ** in forma di conteggio: per ogni N, r, pa, na la somma
  con segno (+1 se Q(c) ≡ pa, −1 se ≡ na) sui vettori c dei 5-nuclei con 8(|κ|+1) = N e Σ i cᵢ ≡ r è θ_N(φ_L).
  La mappa c ↦ (U, A, B, v) è una biiezione sulla classe L_r con inversa esplicita (`toV`, `ofV`); la scatola di
  `coreSet` contiene tutti i nuclei della taglia (`core_mem_box`, `mem_coreSet`).
- `Pi.pi_cores` (`Pi/Final.lean`): unione dei due, conteggi con segno dei 5-nuclei = ε · coefficienti della serie
  theta di φ_R, per le otto identità e ogni N.

- `Pi.cores_conj` (`Pi/Conj.lean`), **Proposizione C (1)**: la coniugazione cᵢ ↦ −c_{4−i} conserva taglia e classe e
  manda Q(c) in 8Σ i cᵢ − Q(c), quindi N_{r,v} = N_{r,3r−v}. Assiomi standard.
- `Pi.lemmaA0` … `Pi.lemmaA3` (`Pi/LemmaA.lean`), **Lemma A in forma theta**: in ogni anello commutativo con
  ζ⁵ = 1 e 1 + ζ + ζ² + ζ³ + ζ⁴ = 0 (ζ = ω^α), per ogni N, Σ ζ^{Q(c)} sui 5-nuclei con 8(|κ|+1) = N e Σ i cᵢ ≡ r è
  ζ^{v₀}(X + (ζ + ζ⁴)Y), v₀ = 4r mod 5, con X, Y combinazioni intere di θ_N(φ_R^H), θ_N(φ_R^G) (Proposizione C, punto 2,
  più Δ e Π). Assiomi: standard più due `native_decide` per ciascuno (i due certificati di quel r). Controllo della convenzione: il numero dei vettori c con
  `size2` = 2n coincide con [qⁿ]E(q⁵)⁵/E(q) per n ≤ 11 (`size2_check_out.txt`).

## Giro 74 (17/12/2026): il prodotto triplo di Jacobi a q = x^c, con z = x^a e con z unità, dimostrato
- `Triple.cauchy` (`Pi/Triple.lean`): teorema q-binomiale di Cauchy in ogni anello commutativo, con i polinomi
  gaussiani definiti dalla regola di Pascal (`gauss`) e `gauss_mul_qp` (gauss·(q;q)_m·(q;q)_{n−m} = (q;q)_n).
- `Triple.finite_jtp`: prodotto triplo finito a q = x^c, z = x^a (a + b = c), da Cauchy con t = −x^{a−cn} nei polinomi
  di Laurent e ritorno in ℤ[X] (`toLaurent_injective`).
- `Triple.jtp_coeff`: **prodotto triplo di Jacobi coefficiente per coefficiente**: per a, b ≥ 1 e n ≥ 2N il coefficiente
  di x^N in ∏_{k<n}(1 − x^{a+ck})(1 − x^{b+ck})(1 − x^{c(k+1)}) è Σ(−1)^j sugli interi j con aj + c·j(j−1)/2 = N
  (limite da gauss(2n, M)·(q;q)_n ≡ 1 mod q^{min(M, 2n−M)+1}). Prova scritta qui: la formalizzazione del libro di
  Grinberg (CC BY-NC, Lean 4.28, 12 500 righe) non è stata usata.
- `Pi.theta_prod`, `Pi.theta_phiR_prod` (`Pi/ThetaProd.lean`): θ_N di un peso prodotto = coefficiente di un prodotto di
  quattro serie; θ_N(φ_R) = coefficiente di ∏ J(a₀ᵢ, kᵢ), J(a₀, k) = X^{k a₀²}·P(X^{40k}), P il prodotto di Jacobi di
  a = 1 (a₀ = 3) o a = 2 (a₀ = 1), k = 1, 1, 1, 5.
- `Pi.cores_eq_prod`, `Pi.cores_eq_prod_{0..3}{H,G}` (`Pi/CoresProd.lean`): conteggi con segno dei 5-nuclei = ε ·
  coefficienti di quei prodotti, per le otto identità e ogni N.
- Assiomi (`axioms_giro74.log`): standard per Triple e ThetaProd; più il `native_decide` del certificato per le otto
  istanze. Controllo numerico dell'enunciato di `jtp_coeff`: `triple_check.py` → `triple_check_out.txt` (486 casi, 0
  discordanze; controllo negativo senza segni: 4 discordanze).
- Comando: `lake build Pi.TripleAxioms Pi.ProdAxioms` (`Pi.lean` non importa questi file: `lake build Pi` da solo non li compila).

- `Triple.finite_jtp_z`, `Triple.jtpz_coeff` (`Pi/TripleZ.lean`): lo stesso con z unità dell'anello dei coefficienti
  (z w = 1, per esempio z = ζ radice quinta): per n ≥ 2N + 2 il coefficiente di X^N in
  ∏_{k<n}(1 − zX^{ck})(1 − wX^{c(k+1)})(1 − X^{c(k+1)}) è Σ(−1)^j z^j sugli interi j con c·j(j−1)/2 = N (j < 0 pesa
  w^{−j}). Il limite usa gauss(n, m)·(q;q)_m = (q^{n−m+1};q)_m (`gauss_qp_tail`), senza cancellazioni. Controllo
  numerico in ℤ/101 con z = 3 (`triple_check_out.txt`, 183 casi, 0 discordanze).
- `Triple.dissect_theta` (`Pi/Dissect.lean`): **5-dissezione della serie theta** Σ_j (−1)^j ζ^{2j} x^{j(j−1)/2} =
  (1 − ζ²)·f(−x¹⁰, −x¹⁵) + (ζ⁴ − ζ³)·x·f(−x⁵, −x²⁰), coefficiente per coefficiente (somme `∑ᶠ` su ℤ, esponenti
  raddoppiati). Vale in ogni anello commutativo per il peso (−1)^j ζ^{(2j mod 5)}, che è (−1)^j ζ^{2j} quando ζ⁵ = 1
  (per j < 0 la formula con ζ^{2j} ha senso solo per ζ invertibile):
  classi j = 5m + s, traslazioni come equivalenze di ℤ, la classe s = 3 si annulla a coppie m ↔ −1 − m (spezzando
  m ≥ 0 / m < 0, quindi senza dividere per 2). Controllo in ℤ[ζ] fino a x²⁰⁰ (`triple_check_out.txt`: 0 discordanze;
  controllo negativo con ζ⁴ + ζ³: 8 discordanze).
- `Triple.dissect_prod` (`Pi/DissectProd.lean`): **la dissezione per i prodotti troncati**. Per ζ⁵ = 1 (in ogni anello
  commutativo), 1 ≤ N e n ≥ 2N + 2, il coefficiente di x^N di ∏_{k<n}(1 − ζ²x^k)(1 − ζ³x^{k+1})(1 − x^{k+1}) (cioè la
  troncatura di (1 − ζ²)(x;x)(ζ²x;x)(ζ⁻²x;x), il fattore k = 0 è 1 − ζ²) è
  (1 − ζ²)·[x^N] P25(10, n) + (ζ⁴ − ζ³)·[x^{N−1}] P25(5, n), con P25(a, n) = ∏_{k<n}(1 − x^{a+25k})(1 − x^{25−a+25k})(1 − x^{25(k+1)})
  la troncatura di f(−x^a, −x^{25−a}). Unisce `jtpz_coeff` (z = ζ², w = ζ³, c = 1: `coeff_jtpz_F1`), `jtp_coeff`
  (c = 25: `coeff_P25_g10`, `coeff_P25_g5`) e `dissect_theta`.
- `Triple.dissect_Q3` (`Pi/DissectProd.lean`): **la dissezione nella forma dell'articolo**, troncata. In un dominio con
  ζ⁵ = 1 e ζ ≠ 1, per 1 ≤ N e n ≥ 2N + 2: [x^N] Q3(ζ, n) = [x^N] P25(10, n) + (ζ + ζ⁴)·[x^{N−1}] P25(5, n), con
  Q3(ζ, n) = ∏_{k<n}(1 − ζ²x^{k+1})(1 − ζ³x^{k+1})(1 − x^{k+1}) la troncatura di (x;x)(ζ²x;x)(ζ⁻²x;x). Cioè
  (x;x)(ζ²x;x)(ζ⁻²x;x) = f(−x¹⁰, −x¹⁵) + (ζ + ζ⁻¹)·x·f(−x⁵, −x²⁰) coefficiente per coefficiente. Si toglie 1 − ζ (non
  1 − ζ²: (1 + ζ)⁻¹ = −ζ − ζ³ da 1 + ζ + … + ζ⁴ = 0). Controllo con ζ = e^{2πi/5} per N ≤ 60 (0 discordanze; controllo
  negativo con ζ² + ζ³: 4 discordanze).
- `Triple.dissect_Q3_ring` (`Pi/DissectBase.lean`): **la stessa identità in ogni anello commutativo con
  1 + ζ + ζ² + ζ³ + ζ⁴ = 0** (gli anelli del resto di `Pi`, compreso 𝔽₅ con ζ = 1), per cambio di base: ℤ[t]/Φ₅ è un
  dominio (Φ₅ irriducibile su ℤ, quindi primo), la radice soddisfa ζ⁵ = 1 e ζ ≠ 1, e `AdjoinRoot.lift` porta `dissect_Q3`
  in R (`map_Q3`).
- `Triple.Q3_mul_D2` (`Pi/DissectBase.lean`): Q3(ζ, n)·∏_{k<n}(1 − ζx^{k+1})(1 − ζ⁴x^{k+1}) = ∏_{k<n}(1 − x^{5(k+1)}) negli
  stessi anelli, da ∏_{i<5}(1 − ζ^i y) = 1 − y⁵ (`prod_fifth`): la versione troncata di
  1/((ζx;x)(ζ⁻¹x;x)) = (x;x)(ζ²x;x)(ζ⁻²x;x)/(x⁵;x⁵).
- `Pi/DissectSeries.lean`: **le stesse identità nelle serie formali R⟦X⟧**. Una successione di polinomi con
  X^{n+1} ∣ f(n+1) − f(n) (`Stab`) ha limite `lim f` (coefficiente N = quello di f(n) per ogni n ≥ N), e
  `lim (f·g) = lim f · lim g` (`lim_mul`). Con Q3s, D2s, E5s, P25s i limiti dei prodotti troncati:
  `dissect_series` (Q3s = P25s 10 + C(ζ + ζ⁴)·X·P25s 5, cioè (x;x)(ζ²x;x)(ζ⁻²x;x) = f(−x¹⁰,−x¹⁵) + (ζ + ζ⁻¹)x f(−x⁵,−x²⁰)),
  `Q3s_mul_D2s` (Q3s·D2s = E5s) e `Q3s_eq_div` (Q3s = E5s·D2s⁻¹, con `PowerSeries.invOfUnit`: D2s ha termine costante 1),
  in ogni anello commutativo con 1 + ζ + … + ζ⁴ = 0.
- `Triple.inv_D2s_eq` (`Pi/DissectGH.lean`): **1/((ζx;x)_∞(ζ⁻¹x;x)_∞) = G(x⁵) + (ζ + ζ⁻¹)·x·H(x⁵) in R⟦X⟧**, la dissezione
  della Proposizione `prop:closed`, con G(x⁵) = 1/∏_{n≡±1 (5)}(1 − x^{5n}) e H(x⁵) = 1/∏_{n≡±2 (5)}(1 − x^{5n}) definiti come
  inversi di limiti (`G5s`, `H5s`), in ogni anello commutativo con 1 + ζ + … + ζ⁴ = 0. Usa `dissect_series`,
  `Q3s_mul_D2s`, f(−x^{5a}, −x^{25−5a}) = (x²⁵;x²⁵)/R_a (`P25s_eq`) e (x⁵;x⁵) = (x²⁵;x²⁵)/(G(x⁵)H(x⁵)) (`E5s_eq`, per
  raggruppamento dei fattori e `lim_sub`). Controllo con ζ = e^{2πi/5} fino a x¹⁵⁰ (0 discordanze; negativo con
  ζ² + ζ³: 29).
- `Pi/ThetaSeries.lean`: **i P5 di `ThetaProd` come serie**. `P5s_mul_G`: lim P5(1)·G(x) = (x⁵;x⁵)_∞, cioè
  f(−x, −x⁴) = E(x⁵)/G(x); `P5s_mul_H`: f(−x², −x³) = E(x⁵)/H(x), con G(x), H(x) inversi di limiti in ℤ⟦X⟧ (`Gs`, `Hs`).
  `theta_phiR_series`: θ_N(φ_R) è il coefficiente N del prodotto delle quattro serie `Js b 1`, `Js b 5` (limiti in K dei
  fattori J di `theta_phiR_prod`, che sono stabili: `stab_J`). `PHs_eq`, `PGs_eq`: con PHs = f(−x,−x⁴)^r f(−x²,−x³)^{3−r}
  f(−x¹⁰,−x¹⁵) e PGs = P_G/x, vale PHs·G^r·H^{3−r}·H(x⁵) = E(x⁵)³E(x²⁵) e PGs·G^r·H^{3−r}·G(x⁵) = E(x⁵)³E(x²⁵): le
  definizioni di P_H, P_G dell'articolo (riga ≈ 2736), in ℤ⟦X⟧.
- `Pi.cores_series_0H` (`Pi/CoresSeries.lean`): **per l'identità (0, H) i conteggi con segno dei 5-nuclei sono
  ε·[X^N] X⁸·P_H(X⁴⁰)**, con P_H la serie di `PHs_eq` e `dil` la dilatazione F(X) ↦ F(X^c) (`coeff_shift_dil`: `lim`
  passa attraverso `expand` e X^s). `Pi.cores_series_3G`: per (3, G) i conteggi sono ε·[X^N] X⁷²·(P_G/x)(X⁴⁰), cioè
  X³²·P_G(X⁴⁰). **`Pi.cores_series`** (e le otto istanze `cores_series_rX'`): per tutte e otto le identità i conteggi con
  segno sono ε·[X^N] X^s·F(X⁴⁰), con s = b₀² + b₁² + b₂² + 5b₃² e F = f(−x^{a₀},−x^{5−a₀}) f(−x^{a₁},−x^{5−a₁})
  f(−x^{a₂},−x^{5−a₂}) f(−x^{5a₃},−x^{25−5a₃}), aᵢ = aOf(bᵢ), bᵢ = a₀(r, ·, i): ogni fattore è E(x⁵)/G(x), E(x⁵)/H(x),
  E(x²⁵)/G(x⁵) o E(x²⁵)/H(x⁵) (`P5s_mul_G`, `P5s_mul_H`, `P25s_eq`). Assiomi: gli standard più il `native_decide` del
  certificato. **`Pi.cores_series_PHG`** (otto istanze `cores_series_PHG_rX`): la forma dell'articolo per tutte e otto,
  ε·[X^N] X^{8(r+1)}·P_H(X⁴⁰) per H ed ε·[X^N] X^{8(r+1)+40}·(P_G/x)(X⁴⁰) per G (i valori di a₀ per casi, poi `ring`).
- `Pi.J31`, `J11`, `J15`, `J35`, `prodJ_0H`, `prodJ_3G` (`Pi/CoresProd.lean`): i fattori J con scarto e scala espliciti
  (x = X^40): il prodotto dell'identità (r, H) è X^{8(r+1)}·expand 40 (P5(1)^r P5(2)^{3−r} expand 5 P5(2)), quello di
  (r, G) X^{8(r+1)+40}·(… expand 5 P5(1)); scritti per esteso per (0, H) e (3, G).

## Giro 75 (17/12/2026): il Teorema `conj:Adiss` per r = 0…3 in Lean
- `Pi.E1s_eq` (`Pi/Step1.lean`): (x;x)_∞ = G(x)⁻¹H(x)⁻¹(x⁵;x⁵)_∞ in ℤ⟦X⟧ (raggruppamento dei fattori per classi mod 5).
- `Pi.step1`: **passo 1 di `conj:Adiss`**, P_H + (ζ + ζ⁴)·x·(P_G/x) = E(x⁵)³·G(x)^{1−r}H(x)^{r−2}·F(ζ, x) in R⟦X⟧, per ogni
  anello commutativo con 1 + ζ + … + ζ⁴ = 0 e r ≤ 3, con F(ζ, x) = (x;x)_∞/((ζx;x)_∞(ζ⁻¹x;x)_∞) (`Fs`) e
  G^{1−r}H^{r−2} scritto con G⁻¹ = lim RR1 1, H⁻¹ = lim RR1 2 (`GH`). Usa `dissect_series`, `Q3s_eq_div`, `lim_P5`.
  Assiomi standard.
- `Pi.adiss` (`Pi/Adiss.lean`): **il Teorema `conj:Adiss` per r = 0, 1, 2, 3, nelle variabili dei vettori c**: in ogni
  anello commutativo con ζ⁵ = 1 e 1 + ζ + … + ζ⁴ = 0, per ogni N,
  Σ ζ^{Q(c)} sui vettori c con 8(|κ|+1) = N e Σ i cᵢ ≡ r è c_{α,r}·[X^N] X^{8(r+1)}·D_r(X⁴⁰), con
  D_r = E(x⁵)³G^{1−r}H^{r−2}F(ζ, x) e c_{α,0..3} = 1, ζ⁴, 1 + ζ, −(1 + ζ⁴) (`cA`). Unisce `lemmaA0…3`, `cores_series_PHG`
  (tramite `theta_eq_coeff`) e `step1`; le costanti escono da η² + η = 1 (combinazioni lineari con ζ⁵ = 1 e
  1 + ζ + … + ζ⁴ = 0). Assiomi: standard più gli otto `native_decide` dei certificati (`axioms_giro75.log`).
- Controllo dell'enunciato in un secondo modo: `scripts/k83/adiss_check.py` (definizioni del Lean: `size2`, `lin`, `quad`;
  aritmetica esatta in ℤ[C₅]): 656 coefficienti (α = 1…4, r = 0…3, x^m con m ≤ 40), 0 discordanze; controllo negativo
  (c₂, c₃ con ζ e ζ⁴ scambiati): 328 discordanze (`adiss_check_out.txt`).
- `Pi.lemmaA4` (`Pi/Zero.lean`, `PiFast/Zero.lean`): **la componente A₄ = 0 sui vettori c** (GKS 1990, Teorema 2): in ogni
  anello commutativo con 1 + ζ + … + ζ⁴ = 0, per ogni N, Σ ζ^{Q(c)} sui vettori c con 8(|κ|+1) = N e Σ i cᵢ ≡ 4 è 0. Due
  certificati con lato destro nullo, θ_N(φ_L) = 0 per le classi (2, 3) e (1, 2) di Q mod 5 (`cert4H`: 0 relazioni, basta
  la media su G; `cert4G`: 88 relazioni), più la coniugazione N_{4,v} = N_{4,2−v}: i cinque conteggi sono uguali.
  Certificati generati da `scripts/k81/fine.py 4 H|G 60000 zero`, ricontrollati da `check_cert.py` (PASS; controlli negativi:
  una relazione tolta 16 orbite discordi, certificato vuoto per G 832, `check_cert_r4*_out.txt`); dati Lean da
  `gen_data4.py`. Assiomi: standard più i due `native_decide` (`axioms_giro75.log`). Enunciato controllato dalle definizioni
  del Lean: `scripts/k83/a4_check.py` (|κ| ≤ 200: 40 taglie, cinque conteggi uguali; controllo negativo classe 3: 40 taglie
  diverse). Prova diversa da quella di GKS (azione libera): qui identità theta con certificato.
- Con `Pi.adiss` e `Pi.lemmaA4` il Teorema `conj:Adiss` è in Lean per intero **nelle variabili dei vettori c**; fuori resta
  la biiezione nuclei ↔ vettori c (GKS 1990), come in tutto il progetto.

## Giro 77 (17/12/2026): Lemma K nella forma dell'articolo e Proposizione R
- `Pi.T1_dissect`, `Pi.T2_dissect`, `Pi.lemmaK_dissect` (`Pi/PropR.lean`): T_a = Σ_{s=1}^4 q^s·bK a s (q⁵) per a = 1, 2, con
  bK 1 = (E²G²/H, E²G, E²H, 0), bK 2 = (0, E²G, −E²H, E²H²/G) (E = E(x⁵), G = G(x), H = H(x), x = q⁵): è `lem:Bdiss` per le
  somme doppie, B_s = ψ₁·bK 1 s + ψ₂·bK 2 s. Da `Kron.lemmaK_T1`, `lemmaK_T2` e `expand 5` (G(x) ↦ G(q⁵), E(x⁵) ↦ E(q²⁵)).
- `Pi.propR`: in R⟦X⟧, per ogni anello commutativo e ogni ζ, ψ₁, ψ₂,
  Σ_{r=0}^{3} c_{α,r}·E(x⁵)³G^{1−r}H^{r−2}F(ζ,x)·B_{4−r} = K·E(x⁵)⁵F(ζ,x), K = ψ₂c₀ + (ψ₁−ψ₂)c₁ + (ψ₁+ψ₂)c₂ + ψ₁c₃
  (algebra: G^{1−r}H^{r−2} si cancella con B_{4−r}). `Pi.propR_closed`: con 1 + ζ + … + ζ⁴ = 0,
  K·E(x⁵)⁵F(ζ,x) = E(x)·K·E(x⁵)⁵(G(x⁵) + (ζ+ζ⁴)xH(x⁵)) (da `inv_D2s_eq`). `Pi.propR_vanish`: il coefficiente di x^n di
  K·E(x⁵)⁵(G(x⁵) + (ζ+ζ⁴)xH(x⁵)) è 0 per n ≡ 2, 3, 4 (mod 5).
- `Pi.coeff_Tk`, `Pi.Bser_eq`, `Pi.lemmaK_Bser` (`Pi/Bj.lean`): il coefficiente di q^t di S(a,b) − S(5−a,5−b) come somma sui
  divisori di t; B_j(q) = Σ_{5∤t}(Σ_{k|t} ψ_j(k))q^t, con ψ_j dispari modulo 5 e valori ψ₁, ψ₂ qualsiasi, è ψ₁T₁ + ψ₂T₂; quindi
  il Lemma K dalla definizione di B_j: B_j = Σ_{s=1}^4 q^s B_s(q⁵).
- `Pi.Aser_dissect`, `Pi.Bser_dissect`, `Pi.Vser_eq`, `Pi.Vser_div`, `Pi.Vser_vanish` (`Pi/Vdef.lean`): A_α (`Aser`, somma di
  ζ^{Q(c)} q^{|κ(c)|} sui vettori c di `coreSet`) e V (`Vser`, V_M = [q^{5M+4}](A_αB_j)) definiti come nel passo 2 della prova
  di C125; A_α = Σ_{r<5} q^r A_r(q⁵) con A₄ = 0 (da `adiss` e `lemmaA4`), B_j = Σ_s q^s B_s(q⁵), V = K E(x⁵)⁵F(ζ,x), V/E =
  K E(x⁵)⁵(G(x⁵) + (ζ+ζ⁴)xH(x⁵)) (`invE` = 1/E) e [x^K]V/E = 0 per K ≡ 2, 3, 4.
- Assiomi: standard per i nove teoremi di `PropR`/`Bj`; standard più i dieci `native_decide` per `Aser_dissect`, `Vser_*`
  (`axioms_giro77.log`); `lake build Pi` verde (`build_giro77.log`). Controllo (d) dalle definizioni: `scripts/k84/vdef_check.py`.
- `Pi.psiJ_eq`, `Pi.BserJ_eq`, `Pi.VserJ_div`, `Pi.VserJ_vanish` (`Pi/Psi.lean`): i valori dell'articolo ψ_j(r) = Σ_v e_r(v)ξ^v
  (e_r = `exc`, stessa tabella di `lean/Crank/K125/LemmaN.lean`, ξ = ω^j): ψ(1) = 1, ψ(2) = 1 + ξ² + ξ³, ψ(3) = −ψ(2),
  ψ(4) = −1, quindi B_j = `Bser 1 (1 + ξ² + ξ³)` e la forma chiusa di V/E con i valori dell'articolo.
- `Pi.neck_sum`, `Pi.VserJ_coeff`, `Pi.step2_model` (`Pi/Neck.lean`; Lemma N copiato in `Pi/LemmaN.lean` dal progetto `lean`,
  stesso namespace): per 5 ∤ k la somma di ξ^{Q(m)} sulle collane canoniche di k parti è ψ_j(k); [x^M]V è la somma di
  ζ^{Q(c)}ξ^{Q(m)} sulle tuple (vettore c, k | t parti di taglia t/k, collana m) con |κ(c)| + t = 5M + 4, 5 ∤ t; la sua
  convoluzione con i coefficienti di 1/E si annulla a K ≡ 2, 3, 4. Controllo (e) in `scripts/k84/vdef_check.py`.
- Controllo degli enunciati in un secondo modo: `scripts/k84/propR_check.py` (T_a dalle definizioni di `kz` fino a q³⁹⁹, 0
  discordanze; propR, propR_closed, propR_vanish in F_P esatto, due primi P ≡ 1 mod 5, α = 1…4, fino a x¹⁹⁹, 0 discordanze;
  controlli negativi: segno di bK 2 3 invertito 56 discordanze, K e ζ+ζ⁴ sbagliati 160 e 113; propR_vanish vale per ogni K e ζ,
  quindi non ha controllo negativo, e i coefficienti a n ≡ 0, 1 non nulli sono 80; (c) `lemmaK_Bser` in F_P fino a q³⁹⁹,
  0 discordanze, con ψ non dispari 218).

## Giro 79 (17/12/2026): la cella di Garvan, la Proposizione AB e la Proposizione D(a) come biiezioni
- `Abacus.five_contentCount`, `five_contentCount_Phi`, `contentCount_core` (`Pi/Garvan1.lean`): con r_k il numero delle celle
  (i, j) di contenuto j − i ≡ k (mod 5) e 5m ≥ ℓ perle, 5r_k = |λ| + Σ_a (5[(k+4) mod 5 < a] − a)n_a, cioè la formula
  5r_k = |λ| + Σ_q ε(q − k)n_q del passo 1 di `prop:Sigma`; r_k(λ) = r_k(κ) + w. `garvanC1_eq`, `garvanC1_crank`: la prima
  coordinata di Garvan c₁ = 2r₁ − r₂ + r₃ − 2r₄ è −n₀ + n₁ + n₃ − n₄ esattamente, ≡ crank κ (passo 3 di `prop:AB`).
- `Abacus.contentCount_sub`, `garvanS_core`, `garvanS_eq`, `garvanC3_mod`, `garvanCell_of_not_dvd`, `garvanCell_of_dvd`
  (`Pi/Garvan2.lean`): r_i − r_{i+1} = n_i; s = r₀ − Σ(r_i² − r_ir_{i+1}) è 0 esatto sui nuclei e w su ogni λ; c₃ di Garvan
  (3.7), con l'ultimo floor letto come livello della perla fittizia y_i ≡ i in [−ℓ−5, −ℓ−1] (la lettura dell'articolo),
  soddisfa c₃ ≡ Σ_a a|Q_a| (Lemma 2.1 di Garvan e c₃(κ) = 0 in un enunciato); `garvanCell` è la cella del Teorema 3.4 di
  Garvan 2001, e vale (crank κ, Σ_a a|Q_a|) per 5 ∤ w, (crank κ, n₂) per 5 | w.
- `Pi.c2_thetaC`, `Pi.card_cell_ij`, `Pi.card_cell`, `Abacus.card_garvanCell_cores` (`Pi/Garvan33.lean`): n₂(θ_iκ′) ≡ crank κ′ + e_i
  con e = (0, 4, 2, 3, 1); le 25 classi (crank, n₂) dei vettori di 25m + 24 sono θ_iθ_j dei vettori di m: **il Teorema 3.3
  di Garvan** nella forma usata, sui 5-nuclei con `garvanCell`.
- `Abacus.partAEquiv`, `partBEquiv`, `cellEquiv` (`Pi/PropAB.lean`): **la Proposizione AB come biiezione**: per n = 25K + 24
  la cella di Garvan (a, b) è in biiezione con A_b ⊔ B (N = 5K + 4, M = K): λ ↦ (γκ, Q) se 5 ∤ w, (γ²κ, Q) se 5 | w, con
  γ = θ_i⁻¹, 3i ≡ a, e il secondo indice j con 3j + e_i ≡ b; A_b non dipende da a, B da nessuno dei due.
- `Abacus.rho`, `fibreEquiv` (`Pi/PropD.lean`): ρ_b, la rotazione dei componenti per c con c|Q| ≡ b, è una biiezione
  A_b ≃ A₀; per statistiche t_A su A₀ e t_B su B, e T = t_A∘ρ_b∘Φ sulla parte 5 ∤ w, t_B∘Φ sulla parte 5 | w, la fibra
  {λ ∈ cella (a, b) : T λ = v} è in biiezione con t_A⁻¹(v) ⊔ t_B⁻¹(v): **la Proposizione D(a)** sulle fibre.
- Assiomi: standard per tutti (`axioms_giro79.log`); `lake build Pi Pi.AbacusAxioms` verde (`build_giro79.log`).
- Controlli dalle definizioni: `scripts/k86/content_check.py` (formule del contenuto, n ≤ 30, 57 258 casi, 0 discordanze;
  ε riflesso: 248 498), `garvan2_check.py` (s = w, r_i − r_{i+1} = n_i, c₃ ≡ Σ a|Q_a| e uguale a `toolkit/ctk.py`,
  28 629 partizioni, 0 discordanze; con il floor stampato 23 202, come nell'articolo), `garvan33_check.py` (25 classi
  uguali a a₅(m) per m ≤ 3 sui vettori e con la cella del toolkit sui nuclei veri di 24, 49, 74), `propab_check.py` (la
  mappa di `cellEquiv` con la cella del toolkit su tutte le partizioni di 24 e 49: iniettiva su ogni cella e con immagine
  A_b ⊔ B enumerati a parte; 62 + 1 = p(24)/25, 6 434 + 507 = p(49)/25).

- `Pi.sizeP_gB2/3/4`, `fB_gB2/3/4`, `gB2/3/4_inj`, `card_fibre_fB2/3/4`, `five_card_fibre_fB2/3/4` (`Pi/PropB.lean`, generato da
  `gen/gen_propB.py` sui dati di `scripts/k72_verifica/rc001/`): **la parte affine della Proposizione B**. Per M ≡ 2, 3, 4 la
  mappa affine g(x) = (Ax + b)/5 sulle coppie di vettori di carica di totale |κ| + |κ'| = T ≡ M è intera, conserva T,
  è iniettiva, e f∘g ≡ f + 1 per la forma lineare f della Remark `rem:C125rule`; quindi le cinque fibre di f sulle coppie
  di totale T hanno lo stesso numero di elementi (5·#{f ≡ v} = #coppie), assiomi standard (`axioms_giro79b.log`, build
  `build_giro79b.log`). Controllo dal file Lean: `scripts/k86/propb_check.py` (21 totali T ≤ 34, 0 discordanze; f + c₁ non
  equidistribuita su 21 di 21).

- `Pi.eq_of_charSum`, `crank_of_charSum`, `charSum_of_crank`, `crank_iff_charSum` (`Pi/Crank5.lean`): **il criterio del
  crank** della sezione «Rank, crank, equidistribution»: per S finito e s : S → ℤ/5, con μ radice quinta primitiva in ℂ,
  le cinque classi hanno la stessa taglia se e solo se Σ_{x∈S} μ^{s(x)} = 0 (il polinomio minimo di μ su ℚ è
  1 + X + … + X⁴, `cyclotomic_eq_minpoly_rat`). Assiomi standard.

- `Abacus.const_of_rot_fix`, `rotStat_rot`, `rotFibreEquiv` (`Pi/PropBrot.lean`) e `Abacus.bcEquiv`, `tB`, `tBEquiv`,
  `fibreEquivB` (`Pi/PropBfull.lean`): **la Proposizione B intera, in forma di biiezione**. Una 5-upla fissata da una
  rotazione non banale è costante; la statistica di rotazione dell'articolo (`rotStat` = k⁻¹ Σ_{i : Q_i = S*} i, S* la
  componente lessicograficamente minima come lista non crescente delle righe, k la sua molteplicità; calcolabile, senza
  scelte: RN-001 del secondo giro di adversarial review, giro 79) cala di c sotto la rotazione Q_i ↦ Q_{i+c} (`rotStat_rot`); sulla parte costante Q = (R, …, R), R ↔ (ρ₀, S) per Littlewood, e la fibra
  t_B = v è Σ_S delle coppie di nuclei di totale M − 5|S| con f ≡ v. `tBEquiv`: per M ≡ 2, 3, 4 le cinque fibre di
  t_B su B sono in biiezione fra loro. `fibreEquivB`: con questa t_B, la fibra {λ ∈ cella (a, b) : T λ = v} è in
  biiezione con t_A⁻¹(v) ⊔ t_B⁻¹(w) per ogni w. Assiomi standard (`axioms_giro79b.log`). Controllo della parte costante
  dalle definizioni: `scripts/k86/propbfull_check.py` (M ≤ 40, 24 valori, fibre uguali; f + c₁ non equidistribuita su 24).

- `Abacus.youngEquivPartition`, `natCard_young` (`Pi/YoungPart.lean`): **il ponte (e)**, i diagrammi di Young di taglia n
  sono in biiezione con `Nat.Partition n` (righe ↔ parti, con `sum_rowLens_eq_card` di Mathlib), quindi sono p(n) e
  formano un tipo finito. Assiomi standard.

## Giro 80 (17/12/2026): equidistribuzione sul modello e statistica dell'azione libera
- `Pi.modelSum`, `modelCount`, `statL`, `model_charSum`, `model_equi` (`Pi/Model.lean`): **il punto 5(d)**. `modelCount K α j v`
  è il numero delle tuple (q, p, c, k, m, π) del modello di R₁(K) (vettore c del nucleo con |κ| = p.1, k | p.2 parti di
  taglia p.2/k, 5 ∤ p.2, collana canonica m ∈ `Neck k`, π partizione di q.2, contata da p(q.2)) con
  L = αQ(c) + jQ(m) ≡ v. Per α, j ≢ 0 e K ≡ 2, 3, 4: `model_charSum` (Σ μ^L = 0 con μ = e^{2πi/5}, da `step2_count` con
  ζ = μ^α, ξ = μ^j primitive) e `model_equi` (le cinque classi hanno la stessa taglia, dal criterio di `Crank5`).
  Assiomi: standard più i dieci `native_decide` dei certificati (`axioms_giro80.log`). Controllo dalle definizioni:
  `scripts/k87/model_check.py` (conteggio diretto, classi uguali per K ≡ 2, 3, 4 e diverse per K ≡ 0, 1).
- `OrbitStat.orbStat`, `orbStat_f`, `fibreShift`, `fibreEquiv` (`Pi/OrbitStat.lean`): per f con f⁵ = id e senza punti fissi
  di f, …, f⁴ su un insieme invariante, e una chiave iniettiva in un ordine lineare, s(x) = −r con f^r(x) il minimo
  dell'orbita (r letto come somma del singoletto degli indici di minimo: nessuna scelta) soddisfa s(f x) = s(x) + 1, e
  f è una biiezione fra le fibre s = v e s = v + 1.
- `Free.key`, `key_injOn`, `free_sigma`, `freeStat`, `freeStat_sigma`, `freeFibreEquiv` (`Pi/FreeStat.lean`): la chiave
  dell'articolo (componenti da T₀, ciascuna come lista non crescente delle parti, ordine lessicografico), iniettiva su
  X S; con il Lemma `lem:free` la statistica di σ₁ ha le cinque fibre in biiezione su X S. Assiomi standard.

- `Diag.ms`, `ofMS`, `piM`, `TM`, `tup`, `supp`, `rebuild`, `rebuild_self`, `eq_of_tup`, `tup_mem_X` (`Pi/Diag.lean`): una
  5-upla di diagrammi come (T, π): π le parti comuni alle cinque componenti (intersezione dei multiinsiemi di parti),
  T_i = Q_i − π; |Q| = |T| + 5|π|, Σ i|Q_i| ≡ Σ i|T_i|; Q è determinata da (T, π); con almeno due taglie T ∈ X.
- `TA.liftS`, `free_liftS`, `statFree`, `freeFibreA` (`Pi/TA.lean`): σ₁ sollevato ad A₀ (κ' e π fissi); sulla parte con
  almeno due taglie le cinque fibre della statistica di σ₁ sono in biiezione.
- `TA.rEquiv`, `card_rFibre`, `card_modelSet` (`Pi/TAR.lean`): la parte di A₀ con una sola taglia è in biiezione con le
  tuple del modello (|π|, |κ'|, c, k, m, π) di R₁(K) (insieme `modelSet K`, tuple piatte); il numero dei suoi elementi
  con L = v è `modelCount K α j v`.
- **`TA.C125`** (`Pi/C125.lean`): **il Teorema C125 per intero**. Per n = 25K + 24, K ≡ 2, 3, 4 (mod 5), α, j ≢ 0:
  125·#{λ ⊢ n : crank₁₂₅(λ) = c} = p(n) per ogni c ∈ (ℤ/5)³, con crank₁₂₅ = (cella di Garvan, T) sui diagrammi di Young
  di Mathlib e p(n) = `Fintype.card (Nat.Partition n)`. Passi: `card_tA` (t_A equidistribuita su A₀), `card_class`
  (le 125 classi equinumerose, con `fibreEquivB`), `classEquiv`, istanze `Finite` di A_b e B. Assiomi (`axioms_giro80c.log`):
  standard più i dieci `native_decide` dei certificati theta (otto di Π, due di A₄ = 0). Le definizioni sono
  `noncomputable` in Lean (inversi in ℤ/5, `ofBeta` di Littlewood con `Classical.choose` su un oggetto unico): la regola
  resta quella esplicita della Remark `rem:C125rule`. Build: `lake build Pi Pi.C125Axioms` (`build_giro80.log`).

## Che cosa resta fuori (lista unica; articolo, supplementare e STATO rimandano qui)
Piano con le stime per i punti 5 e 6: `PIANO-RIDUZIONE.md` (giro 77).
1. **Chiuso nel giro 74.** L'identificazione dei prodotti troncati con P_H, P_G è in Lean per tutte e otto le identità:
   i conteggi con segno sono ε·[X^N] X^{8(r+1)}·P_H(X⁴⁰) (H) e ε·[X^N] X^{8(r+1)+40}·(P_G/x)(X⁴⁰) (G), nelle serie
   formali ℤ⟦X⟧, con P_H, P_G definiti come nell'articolo (`cores_series_PHG`, `PHs_eq`, `PGs_eq`). La numerazione
   resta per i rimandi.
2. **Chiuso nel giro 75.** I prodotti E(x⁵)³G^{1−r}H^{r−2}F(ζ, x) del passo 1 (`Pi.step1`).
3. **Chiuso nel giro 75.** Le costanti c_{α,r} e il Teorema `conj:Adiss` per r ≤ 3 nelle variabili dei vettori c
   (`Pi.adiss`).
4. **Chiuso nei giri 76–77.** Il Lemma K (Kronecker) e la Proposizione R (forma chiusa di V/E): `Kron.D_eq`, `Jac.Es_cube`,
   `Kron.spec`, `Kron.lemmaK_T1/T2`, `Pi.lemmaK_dissect`, `Pi.propR`, `Pi.propR_closed`, `Pi.propR_vanish`, assiomi standard.
   Il Lemma K parte dalla definizione di B_j (`Pi.lemmaK_Bser`). La Proposizione R è un'identità di serie: prende A_r come
   le serie di `Pi.adiss` e B_s come quelle del Lemma K; con V definito come nell'articolo la forma chiusa è `Pi.Vser_div`.
   Gli enunciati valgono per ogni ψ dispari; con i valori ψ_j(r) = Σ_v e_r(v)ω^{jv} sono `Pi.VserJ_div`, `VserJ_vanish`.
5. **Chiuso nel giro 80** (`TA.C125`, `Pi/C125.lean`). Storia: giri 78–79 Littlewood, nuclei ↔ vettori, `lem:free`,
   passo 1 di `prop:AB`, 1/E = Σ p(n)xⁿ, cella di Garvan, Teorema 3.3 di Garvan, Proposizione AB come biiezione,
   Proposizione D(a), Proposizione B intera, criterio del crank, ponte Young ↔ `Nat.Partition`; giro 80 (a) t_A su A₀
   (`Pi/Diag.lean`, `Pi/TA.lean`, `Pi/TAR.lean`, `Pi/C125.lean`: `card_tA`), (c) il conteggio finale p(n)/125
   (`TA.C125`, con le istanze `Finite`), (d) l'equidistribuzione sul modello (`Pi.model_equi`), (e) l'enunciato di C125
   come teorema Lean. Attenzione all'omonimia: `Abacus.Phi` è la mappa nucleo → vettore c, non la Φ di `prop:AB` (che in
   Lean è `cellEquiv`). Fuori dalla catena di C125 e non formalizzate: le Proposizioni D(b) e D(c); il passaggio dalle
   partizioni allo scarto (teorema di trasferimento) è nel progetto `lean/` (`Crank/TR/`), non collegato a `lean-pi`.
6. **Chiuso nel giro 78.** Nuclei ↔ vettori c (GKS 1990, Bijection 2): `Pi/Abacus.lean`, dagli uncini dei `YoungDiagram`
   di Mathlib. `Abacus.isCore_iff_flush` (nessun uncino divisibile per 5 ⇔ insieme β a filo; `isCoreExact_iff_flush` con
   «nessun uncino uguale a 5»), `Phi_charge` (cariche indipendenti dal numero 5m ≥ ℓ di perle), `size2_Phi`
   (2|κ| = 5Σnᵢ² + 2Σ i nᵢ), `Phi_bijective` / `coreEquiv` (5-nuclei ↔ `C4`), `coresOfSize` (nuclei di taglia n ↔
   {c : size2 c = 2n}). Assiomi standard (`axioms_giro78.log`); comando `lake build Pi Pi.AbacusAxioms`. Controllo
   `scripts/k85/gks_bij_check.py` (n ≤ 40, 0 discordanze). Con questo i conteggi sui vettori c di `Delta`, `LemmaA`, `Zero`,
   `Vdef` sono conteggi sui 5-nuclei veri.
7. **Chiuso nel giro 75 sui vettori c.** La componente A₄ = 0 di `conj:Adiss` (GKS 1990, Teorema 2): `Pi.lemmaA4`, con due
   certificati theta (adversarial review giro 75, RN-001, aveva segnalato che mancava dalla lista). Sui nuclei vale il punto 6 (chiuso nel giro 78).

## Come si rilancia
    cd lean-pi
    lake build PiFast           # definizioni e controllo, compilati in nativo (precompileModules)
    ./run_build.sh              # gli otto certificati a due a due, poi Pi.Axioms; log in build.log
    lake build Pi Pi.Axioms     # tutto il progetto e gli assiomi dei teoremi principali (axioms_giro73.log)
    lake env lean Pi/AdissAxioms.lean > axioms_giro75.log   # assiomi di step1 e adiss (giro 75)

`PiFast/Data.lean` è generato da `gen_data.py` a partire da `scripts/k81/cert_r{0..3}{H,G}.json` (coefficienti interi,
n = (1,1,1,1) in tutti). Banco: `lake build bench && .lake/build/bin/bench` (r = 3, H: 73 s di CPU).
