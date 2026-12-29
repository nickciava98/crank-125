# k81 — riga 7, giro 72 (17/12/2026): il Lemma A senza radici dell'unità, e dimostrato

Notazione di `k79/README.md`: c ∈ ℤ⁵ con Σc = 0, |κ| = (5/2)|c|² + Σ i cᵢ, Q = Σ i² cᵢ, x = q⁵,
N_{r,v}(x) = Σ_{|κ| = 5m + r, Q ≡ v (5)} x^m (numero dei 5-nuclei di 5m + r con Q ≡ v), G, H di Rogers–Ramanujan.

## Proposizione C (dimostrata)
1. **Simmetria.** La coniugazione dei nuclei, cᵢ ↦ −c_{4−i}, conserva |κ| e manda Q in 8Σ i cᵢ − Q ≡ 3|κ| − Q (mod 5).
   *Prova:* Σ(−c_{4−i})² = Σcⱼ², Σ i(−c_{4−i}) = −Σ(4 − j)cⱼ = Σ j cⱼ (Σc = 0), Σ i²(−c_{4−i}) = −Σ(4 − j)²cⱼ =
   8Σ j cⱼ − Q; e |κ| ≡ Σ i cᵢ (mod 5). ∎ Quindi **N_{r,v} = N_{r,3r−v}**; il valore fisso è v₀ = 4r (2v₀ ≡ 3r).
2. **Riduzione.** Con ζ⁵ = 1, ζ ≠ 1 e η = ζ + ζ⁻¹ (η² + η − 1 = 0, ζ² + ζ⁻² = −1 − η):

       A_{α,r}(x) = Σ_v ζ^{αv} N_{r,v} = ζ^{αv₀} [ (N_{v₀} − N_{v₀+2}) + η_α (N_{v₀+1} − N_{v₀+2}) ]
                  = ζ^{αv₀} [ (N_{v₀} − N_{v₀+1}) + (1 + η_α)(N_{v₀+1} − N_{v₀+2}) ],

   con N_{v₀+k} = N_{r,v₀+k} e η_α = ζ^α + ζ^{−α}. *Prova:* raccogliere v₀ ± 1 e v₀ ± 2 con il punto 1. ∎
3. Quindi il Lemma A (per i quattro α insieme) è una conseguenza di **otto identità fra serie a coefficienti interi**,
   due per ogni r = 0…3, senza radici dell'unità; per r = 4 le cinque serie sono uguali (GKS 1990, Teorema 2).

## Le otto identità Π (enunciato; verificate fino a x¹⁵⁰ = q⁷⁵⁴, `red8.py 150` → `red8_150_out.txt`; dimostrate più sotto, Teorema Π)
Con P_H = E(x⁵)³E(x²⁵) / (G(x)^r H(x)^{3−r} H(x⁵)) e P_G = x·E(x⁵)³E(x²⁵) / (G(x)^r H(x)^{3−r} G(x⁵)):

    r = 0, 1:  N_{v₀} − N_{v₀+2} = P_H,    N_{v₀+1} − N_{v₀+2} = P_G;
    r = 2:     N_{v₀+1} − N_{v₀+2} = −P_H,  N_{v₀} − N_{v₀+1} = −P_G;
    r = 3:     N_{v₀+1} − N_{v₀+2} = P_H,   N_{v₀} − N_{v₀+1} = P_G.

Il programma estrae dagli N_{r,v} (enumerazione diretta dei nuclei con |κ| ≤ 754) gli esponenti e(n) del prodotto
∏(1 − xⁿ)^{e(n)} con aritmetica razionale esatta e li confronta uno per uno (funzione `motif`, insieme alla potenza di x
e al segno; adversarial review RN-002 del giro 72) con quelli di ±P_H, ±P_G:
e(n) = r per n ≡ ±1, 3 − r per n ≡ ±2 (mod 5); a n ≡ 0 (mod 5) 3 o 4 secondo il fattore 1/H(x⁵) o 1/G(x⁵).
La terza differenza (D01 per r = 0, 1; D02 per r = 2, 3) **non** è un prodotto (controllo negativo: gli esponenti non
sono periodici). Le otto identità sono le stesse differenze già viste in `k79/nrv2_70_out.txt` (fino a x⁷⁰), ora con la
simmetria dimostrata e fino a x¹⁵⁰.

Con la Congettura Π, il punto 2 dà A_{α,r} = ζ^{αv₀}·E(x⁵)³E(x²⁵)/(G^rH^{3−r}) · (a/H(x⁵) + x b/G(x⁵)) con a, b ∈
ℤ[η_α]. **Congettura Π ⇒ Lemma A, con le costanti** (dimostrato; adversarial review RN-001). Passo 1: G(y)H(y) = E(y⁵)/E(y) a
y = x⁵ dà E(x²⁵)/H(x⁵) = E(x⁵)G(x⁵), E(x²⁵)/G(x⁵) = E(x⁵)H(x⁵), quindi
P_H + ηP_G = E(x⁵)⁴/(G^rH^{3−r})·(G(x⁵) + ηxH(x⁵)) = E(x⁵)³G^{1−r}H^{r−2}F(ζ, x)
(dissezione della Proposizione R di k79 ed E(x⁵)/E(x) = GH). Passo 2: Π nel punto 2 e 1/(1 + η) = η; il fattore davanti a
P_H + ηP_G è ζ^{v₀} per r = 0, 1 (1 e ζ⁻¹), −ζ³(1 + η) = 1 + ζ per r = 2, ζ²(1 + η) = −(1 + ζ⁻¹) per r = 3: sono le
c_{α,r} del Lemma A.

## Teorema Π₁ (due delle otto identità, dimostrate in modo elementare; `bij.py`, `sym.py` → `sym_out.txt`)
Le identità Π per (r = 1, P_H) e (r = 3, P_G) sono **dimostrate**. Prova in tre passi.
1. *Lato dei nuclei.* Per la Proposizione Δ (k79), Σ ± q^{|κ|+1} sulle due classi di v è la serie theta
   Σ_{y∈ℤ⁴} φ_L(y) q^{Q(y)/8} della forma Q = y₁² + y₂² + y₃² + 5y₄² (y = (U, A, B, v)), con φ_L periodica mod 20 (le
   condizioni mod 5 di L_r, la parità comune, U + v + A + B ≡ 2U mod 4, peso ±1 sulla classe di v).
2. *Lato del prodotto.* Per il prodotto triplo, E(x⁵)/G(x) = f(−x, −x⁴), E(x⁵)/H(x) = f(−x², −x³),
   E(x²⁵)/H(x⁵) = f(−x¹⁰, −x¹⁵), E(x²⁵)/G(x⁵) = f(−x⁵, −x²⁰), e f(−x^a, −x^{5−a}) = Σ_n (−1)ⁿ q^{((10n+a₀)² − a₀²)/8}
   (a₀ = 3 per a = 1, a₀ = 1 per a = 2; in x⁵ la stessa con 5y²). Quindi ±P_H, ±P_G (per q^{r+1}) sono
   Σ φ_R(y) q^{Q(y)/8} con la **stessa** forma Q e φ_R(y) = ∏ (±1 se yᵢ ≡ a₀ᵢ mod 10, segno (−1)^{(yᵢ−a₀ᵢ)/10}),
   periodica mod 20. Controllo: per ogni valore di Q ≤ 3000 i conteggi con segno dei due lati coincidono, scarto 0, per
   tutte le otto identità (`bij.py`, `bij_out.txt`; confronto nelle due direzioni e scarto fissato a 0 dopo adversarial review RN-003); non c'è una biiezione senza cancellazioni.
3. *Simmetria.* Il gruppo G delle permutazioni con segno di y₁, y₂, y₃ e del segno di y₄ (96 elementi) conserva Q e
   permuta ℤ⁴, quindi Σ φ q^{Q/8} = Σ (φ∘g) q^{Q/8}. Se le medie su G di φ_L e ±φ_R coincidono in ogni punto di
   (ℤ/20)⁴, le serie coincidono. `sym.py` lo controlla su tutti i 160 000 punti: **0 punti diversi per (r = 1, H) e
   (r = 3, G)**; per le altre sei 512–2 112 punti diversi, quindi per loro il criterio con il solo G non basta (non è
   una prova del contrario: servono isometrie razionali della forma, per esempio riflessioni in vettori di norma 8 o 10,
   che legano le classi mod 4 e mod 5). ∎

Quindi, del Lemma A, è dimostrata la parte di r = 1 relativa a P_H e quella di r = 3 relativa a P_G; restano sei
identità Π (congettura, verificate fino a q⁷⁵⁴).

## Teorema Π (le otto identità, dimostrate; `fine.py` → `fine_r{0,1,2,3}{H,G}_out.txt`, giro 72, 17/12 03:20)
**Tutte le otto identità Π valgono; quindi il Lemma A è dimostrato** (con la Proposizione C), senza forme modulari.
Prova (assistita dal calcolo, elementare):
1. *Pesi.* Come nel Teorema Π₁: i due lati sono Σ_y φ(y) q^{Q(y)/8}, Q = y₁² + y₂² + y₃² + 5y₄², φ_L dai nuclei
   (Proposizione Δ), φ_R dai prodotti (prodotto triplo), periodiche mod 20; δ = φ_L − ε_r φ_R.
2. *Classi fini.* K = 20L*, L* = {y pari, Σy ≡ 0 mod 4} = {y : B(y,n) ≡ 0 mod 4 per gli otto n}; ℤ⁴/K ha 5 120 000
   classi, una classe mod 20 è unione di 32 classi di K.
3. *Relazioni vere.* (a) g ∈ G (96 automorfismi interi di Q) conserva K: θ(a + K) = θ(ga + K). (b) Per n = (1, ±1, ±1, ±1),
   Q(n) = 8, la riflessione s_n(y) = y − (B(y,n)/4)·n, B(y,n) = y₁n₁ + y₂n₂ + y₃n₃ + 5y₄n₄, è un'isometria intera di
   L_n = {B(y,n) ≡ 0 mod 4} con s_n(L_n) = L_n, quindi s_n(20L_n) = 20L_n e θ(a + 20L_n) = θ(s_n a + 20L_n) per a ∈ L_n;
   20L_n ⊃ K, e una classe di 20L_n è unione di 8 classi di K.
4. *Certificato.* Sulle G-orbite delle classi di K, partendo dal supporto di δ, la componente chiusa per le relazioni (b)
   ha 1 276 orbite (r = 0, 3) o 1 652 (r = 1, 2), con 375 296 o 577 536 relazioni di rango 338 o 433. δ si riduce a 0
   **in aritmetica razionale esatta** con le relazioni indipendenti: θ(δ) = 0. Per (r = 1, P_H) e (r = 3, P_G) δ è già
   nullo sulle G-orbite (Teorema Π₁). ∎

**Certificato esplicito** (`cert_r{0,1,2,3}{H,G}.json`, scritto da `fine.py`): per ogni identità la lista delle
relazioni (a, n) con il coefficiente razionale c tali che δ = Σ c·(1_{a+20L_n} − 1_{s_n a+20L_n}) sulle G-orbite: 90, 96,
0, 120, 60, 60, 32, 0 relazioni (r = 0 H, 0 G, 1 H, 1 G, 2 H, 2 G, 3 H, 3 G). **Controllore separato** `check_cert.py`
(pesi, classi e riflessioni riscritti da zero, autocontrollo della chiave delle classi su 20 000 coppie casuali,
isometria controllata su ogni relazione): **TUTTI PASS** (`check_cert_out.txt`, 5 s); tre certificati manomessi (un
coefficiente cambiato, il tipo H↔G scambiato, una relazione tolta) danno FAIL (`check_cert_neg_out.txt`). È il formato
da portare in Lean: un calcolo finito su meno di 10⁶ classi.

Esiti, otto su otto: `fine_r0H`, `fine_r0G`, `fine_r1G`, `fine_r2H`, `fine_r2G`, `fine_r3H` «CONTROLLO ESATTO su Q: delta
nello span: True»; `fine_r1H`, `fine_r3G` con componente vuota. **Controlli negativi** (`fine_ctrl_segno.txt`,
`fine_ctrl_solo.txt`, r = 0 con P_H): con il segno del prodotto invertito, e con il solo lato dei nuclei, δ **non** sta nello
span (modulo p e su ℚ). Quello che il calcolo non sostituisce: la correttezza di φ_L, φ_R (ricontrollata da adversarial review al
secondo passaggio, e da `bij.py` sui valori di Q ≤ 3000) e del programma (`canon`, rappresentanti di 20L_n/K e di
20ℤ⁴/K, controllati con `assert`).

**Verifica indipendente V28** (`scripts/k82_indipendente/USCITA.txt`, codice scritto senza vedere k79 e k81): le otto
identità esatte fino a x²⁰⁰⁰; identità algebriche di Δ, esponenti del prodotto triplo, relazioni (isometrie, reticoli
conservati, K ⊂ 20L_n di indice 8) e span esatto su ℚ (python-flint) **PASS 8/8**; 40 bersagli sbagliati fuori dallo span,
ciascuno con un testimone esatto. Due precisazioni di scrittura (φ_L costante sulle classi di K; conteggi per classe e
non per orbita) applicate nell'articolo.

Conseguenze: Lemma A (dimostrato) + Lemma K (Kronecker) ⇒ Proposizione R: la forma chiusa di V/E e l'annullarsi di
[q^K]V/E per K ≡ 2, 3, 4, cioè la parte analitica di C125, **con una seconda prova senza il passo modulare**: prodotto
triplo, identità di Kronecker, Proposizione Δ e un certificato finito di algebra lineare. È la strada verso Lean.

## Letteratura (17/12)
Berkovich–Garvan, arXiv [math/0401012](https://arxiv.org/abs/math/0401012) §3 e Xiong, arXiv
[2610.28186](https://arxiv.org/abs/2610.28186) (ottobre 2026, crank dei 5-nuclei raffinato con il BG-rank): solo la classe
5n + 4 (equidistribuzione, divisibilità per [5]_z); nessuna dissezione per r ≠ 4 e nessuna formula prodotto per le
differenze N(r, k) − N(r, k′). Letti tramite le versioni HTML di arXiv (il PDF non era leggibile); di Xiong mancano
§§11.3–fine: la frase dell'articolo dice «nelle fonti lette» e nomina il limite (adversarial review RN-003). Le identità Π restano da
trattare come nuove.

## Estensione a z generico (`zext.py`, misura, non dimostrazione)
f_r(z) = Σ_{|κ|≡r} z^{v(c)} q^{|κ|}, v = c₁ + c₄ − c₂ − c₃, è una funzione theta in z di indice 4 (f(zq⁵) ∝ z⁻⁴f(z)).
Zeri nell'anello fondamentale a q = 0,1 e q = 0,03 (`zext_160_q01.txt`, `zext_160_q003.txt`): per r = 4 sono le
quattro radici quinte primitive (indipendenti da q, è GKS); per r = 0…3 si spostano con q (per r = 2 e r = 1 tendono a
z³ = −q⁵ con z = −1 e a z⁴ = −q¹⁵ al tendere di q a 0, senza coincidere). Con questa estensione solo r = 4 è un prodotto:
conferma `k79/zeros.py`. La prova delle identità Π passa per le serie intere, non per z generico.

## Relazioni di S₅ (`grp.py`, `idx.py`, `span.py` → `span_out.txt`; misura)
Il lato dei nuclei ha anche la simmetria di S₅ (permutazioni di z = c + ρ/5, ρᵢ = i − 2), che con la mappa di Δ diventa
un gruppo S₅′ di 120 isometrie razionali di Q (`grp.py`: isometrie verificate). ⟨G, S₅′⟩ è **infinito** (più di 2·10⁵
elementi, quindi denominatori non limitati): niente media finita. Il reticolo dei nuclei M₀ = Δ(A₄) ha forma di Smith
(1, 2, 10, 20) (`idx.py`), quindi contiene 20ℤ⁴ e le relazioni θ(b + M₀) = θ(σb + M₀) (σ ∈ S₅′, σb intero) sono relazioni
fra le stesse classi mod 20. Sulle 3 146 G-orbite di (ℤ/20)⁴ le 400 classi di M₀ formano 86 componenti sotto S₅′ e le
relazioni hanno rango 13 (modulo il primo 2 147 483 629): **nessuna delle sei identità rimaste sta nello span di G e
delle relazioni di S₅′ sulle classi di M₀** (R2). È un test modulo p: dice «fuori dallo span su ℚ» solo se il rango di R2
modulo p è quello su ℚ, e non l'ho controllato. Non riguarda le relazioni di S₅′ su classi più fini (116 dei 120 elementi
di S₅′ hanno denominatori 4, 5, 20 e non conservano 20ℤ⁴; adversarial review RN-002 del giro 72): servono relazioni più fini (classi
di 5M₀ ⊃ 100ℤ⁴, o isometrie razionali di altri reticoli del genere).
Anche G con una sola riflessione s_n, n = (1,1,1,1), (2,1,0,1), (1,0,0,1), (2,0,0,1), (1,1,1,0) (Q(n) = 8, 10, 6, 9, 3), genera
un gruppo con più di 5·10⁴ elementi (`grp2.py` → `grp2_out.txt`), quindi infinito: un sottogruppo finito di GL₄(ℚ) ha
ordine al più 1 152 (limite di Minkowski). Questo non esclude altri sopragruppi finiti di G, che non ho classificato; le
sei identità rimaste sembrano chiedere relazioni fra classi di reticoli diversi (θ(a + 20L_n) = θ(s_n a + 20L_n) su L_n = {B(y,n) ≡ 0 mod 4}),
cioè algebra lineare su ℤ⁴/20L_n (640 000 classi): è il prossimo calcolo.
Indizio (`diff1.py 3 H` → `diff1_r3H_out.txt`): per (r = 3, P_H) la differenza delle medie su G sta su **16 G-orbite**, tutte
con Q ≡ 32 (mod 40); le coppie (3,3,3,1) ↔ (2,2,2,2) e (3,3,3,7) ↔ (8,8,8,4), con pesi opposti, sono scambiate dalle
riflessioni s_n, n = (1,1,1,−1) e (1,1,1,1) (B(y,n) = 4 e 44). Una riflessione manda una classe mod 20 in quattro quarti di
classi mod 20 (s_n(20ℤ⁴) ≠ 20ℤ⁴), quindi il conto va fatto sulle classi fini, non sulle orbite mod 20.

## Prossimo passo
Scrivere il certificato in forma rileggibile (le combinazioni delle relazioni per ogni identità, `fine.py` le calcola) e
portarlo in Lean con il prodotto triplo; poi la riduzione dei passi 1–2 di C125 (Proposizione D(a)).
