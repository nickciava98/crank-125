# Fonti per k72_verifica/modulare (lette il 16/12/2026)

Legenda: **LETTO** = testo aperto e citato dall'URL indicato; **NON LETTO** = non accessibile, nessuna citazione a memoria.

## 1. Limite di Sturm per sottogruppi di congruenza qualunque

- **LETTO.** F. Brunault, «Sturm bounds for general congruence subgroups», nota, 28 maggio 2021, Theorem 1 (p. 1). https://perso.ens-lyon.fr/francois.brunault/recherche/Sturm-bound-general.pdf
- Enunciato: «Let Γ be a congruence subgroup of SL2(Z), and let m be the index of ±Γ in SL2(Z). Let f ∈ Mk(Γ) such that ord∞(f) > km/12, in other words an(f) = 0 for 0 ≤ n ≤ ⌊km/12⌋. Then f = 0.» Qui f = Σ an q^{n/w}, w = larghezza di ∞ (n semi-intero se k dispari e ∞ irregolare).
- m = [SL2(Z) : ±Γ]. La §0.1 tratta esplicitamente k dispari con −I ∉ Γ (cuspide regolare/irregolare); p. 2: «in the case −I ∉ Γ, this theorem improves the classical Sturm bound».
- Nostro caso: COPERTO. Γ ∌ −I, larghezza di ∞ = 1 (T ∈ Γ, cuspide regolare), [SL2:Γ0(625)] = 750, [SL2:±Γ] = 1500, bound ⌊5·1500/12⌋ = 625: basta an = 0 per 0 ≤ n ≤ 625. Col bound classico (m = [SL2:Γ] = 3000) sarebbe 1250.
- Versione classica, **LETTA** in W. Stein, *Modular Forms: A Computational Approach* (AMS GSM 79, 2007), Theorem 9.18 (Sturm), https://wstein.org/books/modform/modform/_sources/newforms.txt e newforms.html: «Let m be a prime ideal in the ring of integers O of a number field K, and let Γ be a congruence subgroup of SL2(Z) of index m and level N. Suppose f ∈ Mk(Γ,O) … and ord_m(f) > km/12 … Then f ≡ 0 (mod m)»; m = [SL2(Z):Γ], nessuna ipotesi su −I o parità di k. Corollary 9.20 (Buzzard): per M_k(N,ε,O) basta m = [SL2(Z):Γ0(N)] (per una singola componente M_5(Γ0(625),χ) darebbe 312; per un elemento generico di M_5(Γ) serve Brunault).
- Sturm originale (LNM 1240, 1987, 275–280, Thm 1): **NON LETTO** (Springer dietro login, nessun PDF libero trovato). Stein dice solo «first proved in [Sturm]»; le fonti secondarie lo riportano per Γ0(N) con carattere e coefficienti in un anello di interi modulo un primo: non verificato sul testo.

## 2. Serie di Eisenstein di peso 1

- Diamond–Shurman, GTM 228, Teorema 4.8.1: **NON LETTO** (nessuna copia legittima accessibile; trovata solo una copia non autorizzata, non aperta). Non ne riporto l'enunciato.
- **LETTO** sostituto: W. Stein, *Modular Forms: A Computational Approach*, cap. 5 «Eisenstein Series and Bernoulli Numbers», eq. (4) della pagina HTML (numero nel libro stampato non verificato) e Theorem 5.8, https://wstein.org/books/modform/modform/eisenstein.html. Ipotesi: χ, ψ primitivi di conduttore L, R; E_{k,χ,ψ}(q) = c0 + Σ_{m≥1} (Σ_{n|m} ψ(n) χ(m/n) n^{k−1}) q^m, c0 = 0 se L > 1, c0 = −B_{k,ψ}/(2k) se L = 1. Theorem 5.8: «Suppose t is a positive integer and χ, ψ are as above and that k is a positive integer such that χ(−1)ψ(−1) = (−1)^k. Except when k = 2 and χ = ψ = 1, the power series E_{k,χ,ψ}(q^t) defines an element of M_k(RLt, χψ).» (k = 1 incluso.) Theorem 5.9: al variare di RLt | N, χψ = ε, base di E_k(N, ε).
- Nostro caso: COPERTO con χ_Stein = 1 (L = 1), ψ_Stein = χ mod 5 dispari primitivo (R = 5), k = 1: coefficiente Σ_{d|n} χ(d), c0 = −B_{1,χ}/2; t = 1 → M_1(Γ0(5), χ), t = 5 → M_1(Γ0(25), χ); la differenza sta in M_1(Γ0(25), χ) (M_1(5,χ) ⊂ M_1(25,χ)) e ha termine costante 0. Attenzione: nella notazione di Stein il carattere "nel divisore" è il secondo indice.
- Conferma indipendente **LETTA**: K. Buzzard, «Weight one Eisenstein series» (nota 2002/2012, riassunto di Miyake, senza numeri di teorema), https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/weight_one_eisenstein_series.pdf: χ pari di conduttore L, ψ dispari di conduttore M, c0 = L(ψ,0)/2 se L = 1, cn = Σ_{0<d|n} ψ(d)χ(n/d): «is a new Eisenstein series of level LM and character χψ».

## 3. Theta di classi laterali sotto Γ0(N) (rappresentazione di Weil)

- Scheithauer, IMRN 2009 (8):1488–1545: **NON LETTO** (nessun PDF libero trovato).
- **LETTO** F. Strömberg, «Weil representations associated to finite quadratic modules», arXiv:1108.0202 (Math. Z. 2013), https://arxiv.org/pdf/1108.0202, Lemma 5.13 (p. 16): «If Q has level l and A = (a b; c d) ∈ Γ0(l) then ρQ(A) e_α = e(bdQ(α)) χQ(A) e_{dα}.» Con χQ(A) = εQ(A) εQ,d^{−1} (Def. 5.10), εQ(A) = 1 per segnatura pari, e (Lemma 5.7) εQ,d = (d/|D|) se 4 ∤ l; quindi per segnatura pari e l dispari χQ(A) = (d/|D|). Convenzione (Def. 5.1): ρQ(T)e_γ = e(Q(γ))e_γ, ρQ(S)e_γ = σw(Q)|D|^{−1/2} Σ e(−B(γ,δ))e_δ, σw = e8(−sign Q); nota p. 13: la ρ di Scheithauer è la **duale** di questa.
- **LETTO** R. Borcherds, «Automorphic forms with singularities on Grassmannians», Invent. Math. 132 (1998), arXiv:alg-geom/9609022, Theorem 4.1 (p. 13–14): Θ_M(γτ) = (cτ+d)^{b+/2}(c τ̄+d)^{b−/2} ρ_M(γ) Θ_M(τ), Θ_M = Σ e_γ θ_{M+γ}, con ρ_M(T)e_γ = e((γ,γ)/2)e_γ e ρ_M(S) con fattore √i^{b−−b+}: è la stessa ρQ di Strömberg.
- Conseguenza (DERIVATA da me, non enunciata così nelle fonti): confrontando le componenti, per A ∈ Γ0(l) e k = rango/2, θ_{L+μ}|_k A = (d/|D|) · e(ab·q(μ)) · θ_{L+aμ}, cioè la classe d'arrivo è **aμ = d⁻¹μ** (mod L), non dμ. Se q(μ) ∈ Z il fattore e(ab q(μ)) vale 1 (per aμ, q(aμ) = a²q(μ) ∈ Z).
- Nostro caso: COPERTO se Γ0(625) ⊂ Γ0(l) (l = livello di L'/L, divide 625) e μ ∈ L'. Per L = 5A4 (Gram 5·A4), |D| = det = 5⁴·5 = 3125, segnatura 4, quindi χ(d) = (d/3125) = (d/5), peso 2. Da ricontrollare: che il livello del modulo L'/L sia davvero un divisore di 625 con la vostra normalizzazione di q.

## 4. U_p su M_k(Γ0(N), χ) quando p | N

- Ono, *The Web of Modularity* (CBMS 102, AMS 2004), Prop. 2.22: **NON LETTO** il testo. Visto solo citato: Rouse–Webb, «On spaces of modular forms spanned by eta-quotients», p. 3 (https://users.wfu.edu/rouseja/cv/etaquos.pdf): «if f(z) ∈ Mk(Γ0(N)), then f(z)|V(d) ∈ Mk(Γ0(dN)). (See for example Proposition 2.22 of [14].)»; Jameson, arXiv:1104.5430 §2 la usa per U_7 con carattere (−1/·) su livello 72 → 504. L'enunciato "d | N ⇒ U(d) preserva M_k(Γ0(N),χ)" in Prop. 2.22 è quindi probabile ma non verificato.
- **LETTO** (fonte informale): K. Ribet, Math 274 Spring 1996, scribe notes (lezione 5/2/1996, S. Takahashi), «2. The Hecke Operators on S_k(Γ1(N))», teorema senza numero, https://wstein.org/ribetofficial.tex: f|T_p = Σ a_{pn}q^n + p^{k−1}ε(p) Σ a_n q^{pn}; «ε(p) is considered to be 0 and U_p is used instead of T_p» per p | N; (2) «T_n's preserve S_k(Γ0(N), ε)». Solo cuspidali, appunti non pubblicati: non è una fonte citabile in un lavoro.
- Nostro caso: coperto in sostanza (U_5 su M_3(Γ0(625),χ), 5 | 625; il conduttore di χ non conta, conta che χ sia definito mod N), ma serve ancora una fonte pubblicata letta: Diamond–Shurman §5.2–5.3, Miyake Thm 4.5.x, Atkin–Li o Li 1975 non accessibili da qui.

## 5. η-quozienti (Ono, Teoremi 1.64 e 1.65)

- Ono: **NON LETTO** direttamente. **LETTI** citati alla lettera in Allen–Anderson–Hamakiotes–Oltsik–Swisher, «Eta-quotients of prime or semiprime level and elliptic curves», arXiv:1901.10511 (Involve 13 (2020)), https://arxiv.org/pdf/1901.10511, p. 2–3:
- Thm 1.2 = [Ono, Thm 1.64] (Gordon–Hughes, Newman): f = Π_{δ|N} η(δτ)^{rδ}; se Σ δ rδ ≡ 0 (mod 24) e Σ (N/δ) rδ ≡ 0 (mod 24), allora con k = ½ Σ rδ e χ(d) = ((−1)^k s / d), s = Π δ^{rδ}, «f ∈ M!_k(Γ0(N), χ)», cioè f(Mτ) = χ(d)(cτ+d)^k f(τ) per M ∈ Γ0(N).
- Thm 1.4 = [Ono, Thm 1.65] (Ligozat): per d | N, (c,d) = 1, ordine in c/d rispetto a Γ0(N) = (N/24) Σ_{δ|N} gcd(d,δ)² rδ / (gcd(d, N/d) d δ).
- Nostro caso: COPERTO. η(5τ)⁵/η(τ), N = 5: Σδrδ = 24, Σ(N/δ)rδ = 0, k = 2, s = 5⁵, χ(d) = (5⁵/d) = (5/d) = (d/5). Ligozat: ordine 0 in 0 (d = 1) e 1 in ∞ (d = 5), quindi olomorfa: ∈ M_2(Γ0(5), (·/5)).
