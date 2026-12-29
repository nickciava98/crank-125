# k79 — riga 7: la forma chiusa di C125 ridotta a una dissezione dei 5-nuclei (giro 71, 17/12/2026)

Notazione di `k78/README.md` e dell'articolo (prova di C125, passi 2–3): ω = e^{2πi/5}, A_α(q) = Σ_c ω^{αQ(c)} q^{|κ(c)|}
sui 5-nuclei (c ∈ ℤ⁵, Σc = 0, |κ| = (5/2)|c|² + Σ i cᵢ, Q(c) = Σ i² cᵢ), B_j la serie di Lambert di ψ_j,
V(q) = Σ_M [q^{5M+4}](A_α B_j) q^M. G, H le funzioni di Rogers–Ramanujan, E(q) = (q; q)_∞. In una componente della
5-dissezione la variabile è x = q⁵.

## Enunciati

**Lemma K (dissezione di B_j).** Dimostrato (identità di Kronecker; verificato numericamente fino a q¹⁰⁰⁰).
Con ψ₁ = ψ_j(1) = 1, ψ₂ = ψ_j(2) = 1 + ω^{2j} + ω^{3j}, G = G(q⁵), H = H(q⁵):

    B_j(q) = E(q^25)² · [ ψ₁ q G²/H + (ψ₁+ψ₂) q² G + (ψ₁−ψ₂) q³ H + ψ₂ q⁴ H²/G ].

*Prova.* ψ_j è dispari, quindi B_j = Σ_{a∈{1,2}} ψ_j(a) Σ_{b=1}^{4} (S(a,b) − S(5−a,5−b)), con
S(a,b) = Σ_{k≡a, ν≡b (5), k,ν≥1} q^{kν}. Con k = a + 5n, ν = b + 5m, q^{kν} = q^{ab} (q^{5a})^m (q^{5b})^n (q^{25})^{mn}, e la
differenza è la somma doppia di Kronecker
Σ_{m,n≥0} − Σ_{m,n≤−1} x^m y^n Q^{mn} = (Q;Q)²_∞ θ(xy)/(θ(x)θ(y)), θ(z) = (z, Q/z; Q)_∞, con Q = q²⁵.
Con θ(q⁵) = θ(q²⁰) = 1/G, θ(q¹⁰) = θ(q¹⁵) = 1/H, θ(q²⁵) = 0 (i termini con a + b = 5 si annullano) e
θ(zQ) = −z^{−1}θ(z) (il termine a = 2, b = 4 dà −q³H) si ottiene la formula. La somma doppia, sommata in n, è
Σ_{m∈ℤ} x^m/(1 − yQ^m), e l'identità Σ_m x^m/(1 − yQ^m) = (Q;Q)²θ(xy)/(θ(x)θ(y)) (|Q| < |y| < 1) è quella «nota a
Kronecker» citata da E. Mortenson, *A double-sum Kronecker-type identity*, Adv. Appl. Math. 2017,
[arXiv:1601.01913](https://arxiv.org/abs/1601.01913), §1, che rimanda alla monografia di A. Weil, *Elliptic functions
according to Eisenstein and Kronecker* (Springer 1976) per la prova di Kronecker. Controllo: `chain.py 1000` (parte (1)).

**Lemma A (dissezione dei 5-nuclei pesati).** **Dimostrato il 17/12 (giro 72), `scripts/k81/README.md` (Proposizione C e Teorema Π).** Prima: congettura, verificata numericamente (esatta in ℤ[ω], fino a x²⁰⁰ = q¹⁰⁰⁴,
per α = 1, …, 4). Per α ≢ 0:

    A_α(q) = Σ_{r=0}^{3} q^r A_r(q⁵),   A_4 = 0,
    A_r(x) = E(x⁵)³ E(x²⁵) / ( G(x)^r H(x)^{3−r} ) · ( a_r / H(x⁵) + x · b_r / G(x⁵) ),

con a_r, b_r ∈ ℤ[ω] costanti (tabella in `adiss_200_out.txt`, base 1, ω, ω², ω³). Più in dettaglio: per ogni residuo r
le cinque serie N_{r,v} (nuclei con |κ| ≡ r e Q ≡ v) prendono tre soli valori, e le differenze sono prodotti
(`nrv2_70_out.txt`), per esempio a r = 0: N₀ − N₂ = E(x⁵)³E(x²⁵)/(H(x)³H(x⁵)), N₁ − N₂ = x E(x⁵)³E(x²⁵)/(H(x)³G(x⁵)).
A_4 = 0 è il teorema di GKS 1990 (Teorema 2: 4n₀ + n₁ + n₃ + 4n₄ = Σ(i−2)²nᵢ ≡ Q(c) − 4|κ| è equidistribuito sui
5-nuclei di 5n + 4, con un'azione libera di ℤ/5, dimostrata in modo combinatorio); le componenti r = 0, …, 3 come prodotti
non sono in GKS (letto: §3, Teorema 1 e 2).

**Lemma A, forma «crank»** (congettura, equivalente; esatta in ℤ[ω] fino a x⁶⁰, `acrank_60_out.txt`, e fino a x²⁰⁰ in
`acrank_200_out.txt`). Con F(ζ, x) = (x;x)_∞/((ζx;x)_∞(ζ⁻¹x;x)_∞), la funzione generatrice del crank di Andrews–Garvan:

    A_{α,r}(x) = c_{α,r} · E(x⁵)³ · G(x)^{1−r} · H(x)^{r−2} · F(ω^α, x),
    c_{α,0} = 1, c_{α,1} = ω^{−α}, c_{α,2} = 1 + ω^α, c_{α,3} = −(1 + ω^{−α}),

cioè A_{α,r} = c_{α,r} · f(−x,−x⁴)^r f(−x²,−x³)^{3−r} · (x;x)(ω^{2α}x;x)(ω^{−2α}x;x) (`aprod.py`: tre theta di nome x⁵ e
una di nome x con radice dell'unità; si passa da una forma all'altra con ∏_j(1 − ω^j xⁿ) = 1 − x^{5n}, e dalla forma
con a_r, b_r con l'identità (1.8) di Huber 2014, che scrive f(−ζ,−ζ⁻¹x) con G(x⁵), H(x⁵)). La serie dei 5-nuclei pesata
con ω^{αQ}, sulla classe |κ| ≡ r, è quindi un prodotto esplicito per la funzione generatrice del crank in ω^α. Non l'ho
trovata in GKS 1990 (letti §3–§5) né in una ricerca sul web (17/12): da trattare come nuova finché non si trova una fonte.

In una sola formula, con u = r(5τ) = q H(q⁵)/G(q⁵) (frazione continua di Rogers–Ramanujan in 5τ):

    A_α(q) = E(q²⁵)³ · G(q⁵)/H(q⁵)² · F(ω^α, q⁵) · P_α(u),   P_α(u) = 1 + ω^{−α}u + (1+ω^α)u² − (1+ω^{−α})u³.

Controlli negativi: qA_α non è eisensteiniana (a(p) non è affine in p sulle classi p mod 25, `eis.py`), quindi la strada
«serie di Lambert» non basta; A_α non è c·E(q⁵)E(q²⁵)F(ω^α,q⁵)F(ω^β,q) per nessun β (`adouble.py`, fino a q¹⁵⁰).

**Proposizione R (riduzione).** Dimostrata (algebra), verificata numericamente. Lemma A e Lemma K implicano

    V(x) = E(x) E(x⁵)⁴ E(x²⁵) · ( W0 / H(x⁵) + x W1 / G(x⁵) ) = E(x) E(x⁵)⁵ ( W0 G(x⁵) + W1 x H(x⁵) ),
    W0 = ψ₂a₀ + (ψ₁−ψ₂)a₁ + (ψ₁+ψ₂)a₂ + ψ₁a₃,   W1 = idem con b_r,

cioè la forma chiusa di `k78` (le W0, W1 così calcolate coincidono con quelle di k78 per tutte le 16 coppie,
`chain.py`, parte (2)). In particolare [q^K] V/E = 0 per K ≡ 2, 3, 4 (mod 5): la parte analitica di C125 **senza il passo
modulare**, a meno del Lemma A.

*Prova.* V(x) raccoglie le coppie di componenti con r + s ≡ 4: poiché A_4 = 0, B_0 = 0 e r + s ≤ 7,
V = A₀B₄ + A₁B₃ + A₂B₂ + A₃B₁. Con B_s(x) dal Lemma K (in x: B₁ = ψ₁E(x⁵)²G²/H, B₂ = (ψ₁+ψ₂)E(x⁵)²G,
B₃ = (ψ₁−ψ₂)E(x⁵)²H, B₄ = ψ₂E(x⁵)²H²/G, G = G(x), H = H(x)) ogni prodotto A_rB_s è
E(x⁵)⁵E(x²⁵)/(G(x)H(x)) · (coefficiente) · (a_r/H(x⁵) + x b_r/G(x⁵)); e 1/(GH) = E(x)/E(x⁵). L'ultima forma usa
E(y)/E(y⁵) = 1/(G(y)H(y)) con y = x⁵. ∎

## Forma più semplice (V27, 17/12) e verifica indipendente

La verifica indipendente V27 (`scripts/k80_indipendente/USCITA.txt`, codice scritto senza vedere k78/k79: tutti e sei i
punti PASS, controllo negativo rilevato) ha notato che con il Lemma A nella forma «crank» ogni prodotto A_r·B_{4−r} si
riduce a E(x⁵)⁵·F(ω^α, x) (i fattori G^{1−r}H^{r−2} si cancellano con quelli di B_{4−r}). Quindi, **dimostrato a meno del
Lemma A**:

    V(x) = K_{α,j} · E(x⁵)⁵ · F(ω^α, x),   K_{α,j} = ψ₂c₀ + (ψ₁−ψ₂)c₁ + (ψ₁+ψ₂)c₂ + ψ₁c₃,
    V/E = K_{α,j} · E(x⁵)⁵ / ((ζx;x)(ζ⁻¹x;x)) = K_{α,j} · E(x⁵)⁵ · (G(x⁵) + (ζ+ζ⁻¹) x H(x⁵)),   ζ = ω^α,

con la dissezione classica 1/((ζx;x)(ζ⁻¹x;x)) = (x;x)(ζ²x;x)(ζ⁻²x;x)/(x⁵;x⁵) = G(x⁵) + (ζ+ζ⁻¹)xH(x⁵) (prodotto triplo di
Jacobi, n diviso mod 5, la classe n ≡ 3 si annulla a coppie n ↔ 1−n). `kform.py` → `kform_400_out.txt`: la
dissezione fino a x⁴⁰⁰ per α = 1..4, e W0 = K, W1 = K(ω^α+ω^{−α}) uguali a k78 per le 16 coppie. La terza coordinata di
C125 è governata dallo stesso prodotto 1/((ζx;x)(ζ⁻¹x;x)) del crank di Andrews–Garvan modulo 5.

## Cosa cambia per la riga 7
La prova di C125 passa oggi per il passo modulare (Sturm su G(625)), fuori da Lean. Con questa riduzione il pezzo non
elementare si restringe a **un'identità fra serie theta di rango 4** (Lemma A: classi di A₄ con due congruenze mod 5,
uguali a prodotti di quattro theta di rango 1). Per Lean servirebbero, oltre alla riduzione dei passi 1–2 di C125 (Proposizione D(a), azione libera,
Σ_{R₁(K)} ω^L = [q^K]V/E: non ancora in Lean, `Link125.lean` è uno schema): Lemma A, l'identità di Kronecker, il prodotto
triplo di Jacobi; nessuno è in mathlib (dicembre 2026, da verificare quando si comincia). Prossimo passo: una prova del
Lemma A, con il metodo di Berkovich–Garvan (sotto).

## Strada per una prova del Lemma A (piano, non eseguito)
Letteratura letta il 17/12: GKS 1990 §3–5 (solo la componente 4, con un'azione libera); Berkovich–Garvan, arXiv
math/0401012 e math/0602362 (Adv. Appl. Math., BG-rank): nessuna identità con ω elevato a una forma lineare nel vettore dei
nuclei, ma un metodo che si adatta. Con il vincolo Σnᵢ = 0 tolto e una variabile z per Σnᵢ, la somma su tutto ℤ⁵ è un
prodotto di cinque theta di Jacobi in z: P(z) = ∏_{j=0}^{4} θ(z ω^{αj²} q^j; q⁵), θ(y; q⁵) = Σ yⁿ q^{5n²/2}. La classe
|κ| ≡ r si ottiene con la media su s di ω^{s(Σ i nᵢ − r)}, che per ω^{αj² + sj} = ω^{α(j+c)²}·cost (c = s(2α)⁻¹) è uno
spostamento ciclico di j: ogni termine diventa un coefficiente [z^m] dello stesso P(z). I fattori si appaiano j ↔ 5 − j
(stessa torsione ω^{±α}) e il prodotto di due theta con ab = cd si scrive con la formula di Berndt usata da
Berkovich–Garvan (6.10); poi equazione funzionale in z e confronto in un punto, come la loro prova di (1.10). Tutto con il
prodotto triplo: è la via elementare, e formalizzabile, verso il Lemma A.

Primo passo fatto (`tz.py` → `tz_300_out.txt`, α = 1, fino a q¹⁵⁰, *verificato numericamente*): senza il vincolo Σnᵢ = 0,
ogni coefficiente T_{r,m} = [z^m] della serie della classe r (Σ i nᵢ ≡ r) è F(ω^α, q⁵) per una costante di ℤ[ω] per una
serie a coefficienti razionali; sono nulli T_{0,2}, T_{0,4}, T_{2,3}, T_{4,0}, T_{4,1}. Quindi tutta la dipendenza da ω
della funzione theta in z della classe r sta nel fattore F(ω^α, q⁵): è questo che la prova deve spiegare (le coppie
j ↔ 5 − j di P(z) hanno la stessa torsione ω^{±α}).

Osservazione (*dimostrato*, immediato): Q(c) = Σ i²cᵢ è **lineare** in c, quindi A_α è la serie theta del reticolo A₄
(scalato, con il vettore ρ nel termine Σ i cᵢ) valutata nel punto di torsione α·(0, 1, 4, 4, 1)/5 del toro. Il punto non
è regolare: lo fissano le trasposizioni (1 4) e (2 3) del gruppo di Weyl S₅. Per i punti regolari le serie di questo tipo
sono prodotti (identità di Macdonald per A₄^{(1)}, formula di Kac–Peterson nei punti ρ/h); qui ci si aspetta un prodotto
solo dopo la dissezione, ed è quello che il Lemma A dice. È la seconda strada, alternativa a quella di Berkovich–Garvan.

## Il Lemma A ridotto a un'identità fra prodotti di theta di Jacobi (giro 71, 17/12 notte)
**Proposizione Δ** (*dimostrata*: algebra lineare; controllata in `diag.py`, `diag2.py`, `four.py`). Per c ∈ ℤ⁵ con Σc = 0
si ponga d = c₁ − c₄, e = c₂ − c₃ e
  U = 5(c₁+c₂+c₃+c₄) + 2,  v = c₁ + c₄ − c₂ − c₃,  A = 3c₁ + c₂ − c₃ − 3c₄ − 2,  B = c₁ − 3c₂ + 3c₃ − c₄.
Allora 8(|κ(c)| + 1) = U² + 5v² + A² + B², Q(c) ≡ v e Σ i cᵢ ≡ r con A ≡ 3 − 2r, B ≡ r (mod 5). La parte lineare ha
determinante −400 e l'immagine è L = ⊔_r L_r, L_r = {U ≡ 2, A ≡ 3 − 2r, B ≡ r (mod 5); U, v, A, B della stessa parità;
U + v + A + B ≡ 2U (mod 4)} (indice 25 · 16 = 400: la mappa è una biiezione). Con i caratteri delle due condizioni
modulo 4 (1 e i^{U+v+A+B}):

  Σ_{κ 5-nucleo, |κ|≡r} ω^{αQ(c)} q^{|κ|+1} = ½[Π(0,1) + Π(0,i) + Π(1,1) − Π(1,i)],
  Π(p,λ) = T_p(λ; U≡2) · T_p^{(5)}(λω^α) · T_p(λ; A≡3−2r) · T_p(λ; B≡r),

con T_p(μ; x≡a) = Σ_{x≡p (2), x≡a (5)} μ^x q^{x²/8} e T_p^{(5)}(μ) = Σ_{v≡p (2)} μ^v q^{5v²/8}: ciascuno è un prodotto
triplo di Jacobi. Controllo `four.py` → `four_60_out.txt` (α = 0, 1, 2; r = 0…4; fino a q⁶⁰): TUTTO OK.

Conseguenze (`four2.py` → `four2_60_out.txt`):
- per r = 0 e r = 4 il termine Π(1,i) è nullo (theta dispari su una classe simmetrica: B ≡ 0, rispettivamente A ≡ 0);
- per r = 4 resta Π(0,1) + Π(0,i) + Π(1,1) = 0 a ω^α primitiva (verificato numericamente, |·| < 10⁻¹⁴): è il Teorema 2
  di GKS (componente 4 nulla) scritto come identità a tre termini fra prodotti di quattro theta, del tipo dell'identità
  quartica di Riemann;
- il Lemma A per r = 0…3 è un'identità dello stesso tipo (a tre termini dopo il Lemma P, sotto), con membro destro
  c_{α,r}·E(x⁵)³G^{1−r}H^{r−2}F(ω^α, x). L'estensione naturale con z generico al posto di ω^α e
  (x;x)(z²x;x)(z⁻²x;x) al posto di F non vale (`zeros.py`, test numerico in 7 punti a q = 0,3: L_r(z) non si annulla dove
  si annullerebbe quel membro destro); altre estensioni non sono escluse. Indica che la prova userà ω⁵ = 1, per esempio con la 5-dissezione dei
  fattori T_p e l'identità di Riemann (o la formula di Berndt di Berkovich–Garvan (6.10)).
**Lemma P** (*dimostrato*, prodotto triplo; costanti controllate in `four4.py` → `four4_40_out.txt`). Sia
D̃_r = q^{r+1}E(x⁵)³G(x)^{1−r}H(x)^{r−2}F(ζ, x), x = q⁵, ζ = ω^α. Allora Π(1,i) = 0 per r = 0, 4 e
Π(1,i) = ε_r(ζ − ζ⁻¹)·D̃_r con ε = (+1, −1, −1) per r = 1, 2, 3.
Prova. Per x ≡ a′ (mod 10) dispari, Σ i^x q^{x²/8} = i^{a′}q^{a′²/8} f(−q^{5(5+a′)/2}, −q^{5(5−a′)/2})
= i^{a′}q^{a′²/8}(x^{(5+a′)/2}, x^{(5−a′)/2}; x⁵)(x⁵; x⁵), cioè E(x⁵)/H, E(x⁵)/G, 0, −x⁻¹E(x⁵)/G, −x⁻²E(x⁵)/H per
a′ = 1, 3, 5, 7, 9. Il fattore in v è iζq^{5/8} f(−ζ²x, −ζ⁻²) = i(ζ − ζ⁻¹)q^{5/8}(x;x)(ζ²x;x)(ζ⁻²x;x)
= i(ζ − ζ⁻¹)q^{5/8}F(ζ, x)E(x⁵)/E(x), con la dissezione della Proposizione R. Le classi (U, A, B) sono a′ = (7, 1, 1),
(7, 9, 7), (7, 7, 3) per r = 1, 2, 3, e B ≡ 0 (r = 0), A ≡ 0 (r = 4) danno a′ = 5. Si moltiplica e si usa
E(x⁵)/E(x) = GH: per r = 1 il segno è i¹⁰·(−1) = +1 e la potenza q^{56/8}x⁻¹ = q²; per r = 2, i²⁴·(−1)³ = −1 e q^{23}x⁻⁴ = q³;
per r = 3, i¹⁸·(+1) = −1 e q^{14}x⁻² = q⁴. ∎

**Quindi il Lemma A equivale a (S)** (*congettura*, verificata fino a q⁴⁰ per α = 1…4, `four4.py`):

  S_r := Π(0,1) + Π(0,i) + Π(1,1) = s_r·D̃_r,  s = (2, ζ+ζ⁻¹, 2+ζ+ζ⁻¹, −(2+ζ+ζ⁻¹)) per r = 0…3,  S_4 = 0,

un'identità fra tre prodotti di quattro theta e un prodotto. S_4 = 0 è dimostrata (Teorema 2 di GKS con Δ e P); la
congettura è (S) per r = 0…3. Le costanti s_r sono reali,
come deve essere: S_r è invariante per ζ ↔ ζ⁻¹ (v ↔ −v), mentre Π(1,i) cambia segno.

Osservazione (lettura strutturale, non verificata in letteratura). L'esponente (5/2)|c|² + Σ i cᵢ è la gradazione principale
del modulo di base di A₄^{(1)}: senza torsione Σ_c q^{|κ|} = E(q⁵)⁵/E(q) è il numeratore della specializzazione principale
del suo carattere (che dà ∏_{5∤n}(1−qⁿ)⁻¹, formula del numeratore di Lepowsky). Il peso ω^{αQ(c)} corrisponde a
e^{−α_i} ↦ ω^{−α(2i+1)}q sulle radici semplici: una specializzazione principale deformata da radici dell'unità. Se la
teoria delle specializzazioni (Kac, cap. 10; Lepowsky) copre questo caso, darebbe una prova del Lemma A componente per
componente; da controllare sui testi.

## File
- `split.py` → `split_80_out.txt`, `diag.py`, `diag2.py`, `cosets.py` → `cosets_out.txt`, `four.py` → `four_60_out.txt`,
  `four2.py` → `four2_60_out.txt`, `four3.py`, `four4.py` → `four4_40_out.txt`, `zeros.py`, `tz.py` → `tz_300_out.txt`: Proposizione Δ e i suoi controlli.
- `nrv.py`, `nrv2.py` → `nrv2_70_out.txt`: le serie N_{r,v} e le differenze come prodotti (esponenti periodici mod 25).
- `adiss.py` → `adiss_80_out.txt`, `adiss_200_out.txt`: Lemma A, coefficienti a_r, b_r, 0 discordanze.
- `chain.py` → `chain_400_out.txt`, `chain_1000_out.txt`: Lemma K fino a q^400 e q^1000, e W0, W1 della Proposizione R
  uguali a k78.
- `tgen.py` → `tgen5_a2_out.txt`, `tgen7_out.txt`: il test «A_{α,r}/F(ω^β,x) è un prodotto» ritrova t = 5 (β = ±α) e per
  t = 7 (α = 1, x ≤ 18) non trova nessun β su nessuna componente: la forma non passa a 7, coerente con la riga 6
  (la forma di C125 non si estende a 343).
- `lam.py`: le serie di Lambert f₁, f₂ da sole non sono prodotti (controllo negativo).
