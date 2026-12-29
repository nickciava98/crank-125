# Riga 16 (d) — il passo di modularità di C125, a uno a uno (16/12/2026, giro 65)

Ogni affermazione della prova (article.tex, `thm:C125`, paragrafo «Modularity» e «Sturm bound»), con il controllo fatto
e la fonte. Le fonti lette sono in `FONTI.md`. Etichette: **D** dimostrato qui (conto a mano riportato), **N** verificato
numericamente, **F** coperto dalla fonte citata.

1. |κ(c)| + 1 = (5/2)|c + v|², v = ((i−2)/5)ᵢ. **D**: (5/2)|c+v|² = (5/2)|c|² + Σ(i−2)cᵢ + (5/2)·10/25 = |κ| + 1
   (Σcᵢ = 0). ω^{αQ(c)} dipende solo da c mod 5ℤ⁵. **D**.
2. qA_α è combinazione di theta di classi laterali del reticolo pari (5Λ, (5/2)|·|²), Λ = A₄, rango 4, livello 625.
   **D**: il duale di 5Λ per B(x,y) = 5x·y è (1/25)Λ*, e (5/2)|y|² ∈ ℤ su Λ* (norme 4/5, 6/5 dei vettori di colla),
   quindi q(x) ∈ (1/625)ℤ sul duale: livello 625; μ = c₀ + v sta nel duale (25 v·y ∈ 5ℤ). **N**: ognuna delle cinque
   serie razionali qA^(u) (nuclei con Q(c) = u) sta in M₂(Γ₀(625)) ⊕ M₂(Γ₀(625), (·/5)) = M₂(G(625)) a carattere
   banale (dim 77 + 78, coefficienti q⁰…q⁹⁰⁰, limite di Sturm dello spazio 250; controllo negativo: un coefficiente
   alterato a q⁷⁰⁰ esce dallo spazio) — `membri.gp`, `membri2_out`.
3. Formula di trasformazione per γ ∈ Γ₀(625). Nell'articolo è scritta **senza fonte** e con la classe d'arrivo L + dμ;
   nella forma standard (rappresentazione di Weil, vedi `FONTI.md` §3) la classe d'arrivo è L + aμ = L + d⁻¹μ.
   Per la prova è indifferente: a ≡ d⁻¹ (mod 625) e d ≡ 1 (mod 5) ⇔ a ≡ 1 (mod 5), e il peso ω^{αQ} è invariante
   sotto μ ↦ d^{±1}μ (punto 4). **Correzione editoriale**: scrivere aμ (o d⁻¹μ) e citare la fonte.
4. Per d ≡ 1 (mod 5): dμ = (dc₀ + (d−1)v) + v con (d−1)v ∈ Λ, e Q(dc₀ + (d−1)v) ≡ Q(c₀) + ((d−1)/5)·Σi²(i−2) =
   Q(c₀) + 8(d−1) ≡ Q(c₀) (Σi²(i−2) = 40). **D**. e(b·d·q(μ)) = 1 perché q(μ) = |κ|+1 ∈ ℤ. **D**.
   χ_L(d) = (disc/d) con disc = 5¹³ (Gram di 5Λ per B: 125·Gram(A₄)), = (5/d) = (d/5) = 1. **D** (forma del carattere: `FONTI.md` §3).
5. B_j ∈ M₁(Γ₀(25) ∩ Γ₁(5)). **D**: ψ_j è dispari (e₄ = −e₁; ψ_j(3) = ω^j + ω^{4j} = −1 − ω^{2j} − ω^{3j} = −ψ_j(2)),
   quindi B_j = ψ_j(1)·B_re + ψ_j(2)·B_im con B_re, B_im le parti reale e immaginaria di Σ_{5∤t}Σ_{k|t}χ(k)q^t, χ(2) = i;
   E_1^{1,χ}(τ) − E_1^{1,χ}(5τ) ha coefficiente Σ_{k|t}χ(k) per 5∤t e 0 per 5|t (χ(5) = 0), termine costante cancellato. **F**
   (`FONTI.md` §2). **N**: B_re e B_im stanno in M₁(Γ₀(25), χ) ⊕ M₁(Γ₀(25), χ̄) (Conrey 7, 18 mod 25; dimensione reale 6;
   q⁰…q⁹⁰⁰).
6. qC = η(5τ)⁵/η(τ) ∈ M₂(Γ₀(5), (·/5)). **D** con il criterio degli η-quozienti (`FONTI.md` §5): Σδr_δ = 24, Σ(5/δ)r_δ = 0,
   carattere ((−1)²·5⁵/d) = (d/5), ordini di Ligozat 0 nella cuspide 0 e 1 in ∞. Nell'articolo è **senza fonte**: aggiungere
   [Ono04, Thm 1.64–1.65]. **N**: membro di M₂(Γ₀(5),(·/5)) su q⁰…q⁹⁰⁰.
7. g = U₅(qA_αB_j)·qC ∈ M₅(G(625)). U₅ preserva M_k(Γ₀(625), χ) per 5 | 625 (`FONTI.md` §4): nell'articolo il passo
   è **implicito e senza fonte**; M_k(G(625)) = ⊕ M_k(Γ₀(625), χ) sui χ di conduttore | 5, quindi U₅ preserva
   M₃(G(625)). **N**: le dieci forme razionali G_{u,e} = U₅(qA^(u)B_e)·qC, di cui g è la combinazione in ℤ[ω], stanno
   in M₅(Γ₀(625), χ) ⊕ M₅(Γ₀(625), χ̄), χ quartico dispari di conduttore 5 (Conrey 182, 443; dim 265 su ℚ(i), 530 su ℚ),
   coefficienti q⁰…q⁹⁰⁰ contro il limite 625 — `peso5.gp`, `peso5_out`; controllo negativo: G₁₁ alterata a q⁸⁰⁰ esce.
8. Proiezione g′ sugli esponenti ≡ 0, 1, 4. **D**: T_u = (1 u/5; 0 1); T_u⁻¹γT_u = (a − cu/5, b + u(a−d)/5 − u²c/25;
   c, d + cu/5): intero perché 625 | c e a ≡ d ≡ 1 (mod 5); d′ ≡ d (mod 125). Quindi g|T_u ∈ M₅(G(625)) (carattere
   banale). **N**: le dieci proiezioni P_{u,e} stanno nello stesso spazio.
9. Carattere λ banale su G(625): **D** (punti 4–6: ogni fattore ha carattere banale su d ≡ 1 mod 5).
10. Indice: [SL₂(ℤ):Γ₀(625)] = 625·6/5 = 750; [Γ₀(625):G(625)] = 4; −I ∉ G(625) (d = −1 ≢ 1); ±G(625) = {d ≡ ±1}
    ha indice 2 in Γ₀(625): [SL₂(ℤ):±G(625)] = 1500. **D**.
11. Sturm: g′ ∈ M₅(G(625)), ord_∞ g′ > 5·1500/12 = 625 ⇒ g′ = 0; gli esponenti di g′ sono K + 2, quindi basta K ≤ 623.
    **D** per norma: f² ha peso 10 su ±G(625); il prodotto dei 1500 traslati f²|γᵢ è una forma di livello 1 e peso
    15 000 con ordine in ∞ ≥ 2·ord_∞ f > 1250 = 15 000/12, quindi nulla (il ∞ di G(625) è regolare: T ∈ G(625)). **F**:
    `FONTI.md` §1.
12. Secondo modo per l'identità S125: sulle forme razionali P_{u,e} la combinazione Σ_u ω^{αu}[ψ_j(1)P_{u,0} + ψ_j(2)P_{u,1}]
    è nulla in ℤ[ω] fino a q⁹⁰⁰ per le 16 coppie, e la stessa combinazione senza proiezione no (360 coefficienti non nulli
    per coppia) — `identita.py`, `identita_out`. Con il punto 7 (appartenenza a uno spazio di dimensione 530 con 901
    coefficienti), è una seconda lettura indipendente da `sturm125.c` e dal codice Lean.

Esito: il passo regge. Correzioni (editoriali, nessuna cambia la prova): fonte e forma aμ della formula di Weil (3),
fonte per U₅ (7) e per l'η-quoziente (6).

## Fonti lette (dettaglio in `FONTI.md`, 16/12/2026)

- **Sturm** (punto 11): Brunault, «Sturm bounds for general congruence subgroups» (nota, 28/05/2021), Thm 1:
  Γ di congruenza, m = [SL₂(ℤ):±Γ], f ∈ M_k(Γ), ord_∞ f > km/12 ⇒ f = 0; tratta peso dispari e −I ∉ Γ. Copre il caso.
  Fonte pubblicata: Stein, *Modular Forms: A Computational Approach* (AMS GSM 79, 2007), Thm 9.18, con m = [SL₂(ℤ):Γ]
  = 3000, cioè limite 1250: coperto anch'esso dai controlli esatti esistenti fino a K = 15 700 (`k62/sturm125.c`) e
  15 625 (V23, `k63_indipendente`). Inoltre la prova per norma del punto 11 è autosufficiente. Sturm 1987 non letto
  (dietro login).
- **Eisenstein di peso 1** (punto 5): DS05 Thm 4.8.1 **non letto**; letto Stein 2007, Thm 5.8 (χ, ψ primitivi,
  χ(−1)ψ(−1) = (−1)^k, E_{k,χ,ψ}(q^t) ∈ M_k(RLt, χψ)): copre E_1^{1,χ}(τ) e E_1^{1,χ}(5τ). Si cita Stein (o entrambi).
- **Weil** (punti 3–4): Borcherds 1998, Thm 4.1, e Strömberg (arXiv:1108.0202), Lemma 5.13 (ρ(A)e_α =
  e(bdQ(α))χ(A)e_{dα}, A ∈ Γ₀(l)) e Lemma 5.7 (χ(A) = (d/|D|)). In componenti: θ_{L+μ}|A = χ(d)·e(ab·q(μ))·θ_{L+aμ}:
  la classe d'arrivo è aμ = d⁻¹μ, non dμ come nell'articolo (innocuo, vedi punto 3). Livello: 625 per (5Λ, (5/2)|·|²)
  (duale (1/25)Λ*, q ∈ (1/625)ℤ con 1/625 raggiunto); la nota di `FONTI.md` che trova 25 usa Λ al posto di 5Λ.
- **U₅** (punto 7): nessuna fonte pubblicata letta. Prova diretta (da mettere nel testo): per γ = (a b; c d) ∈ Γ₀(N),
  p | N, e u mod p, (1 u; 0 p)γ = γ′(1 u′; 0 p) con γ′ = (a+uc, ·; pc, d − cu′) ∈ Γ₀(N), u′ ≡ (a+uc)⁻¹(b+ud) (mod p),
  u ↦ u′ biiettiva; d′ = d − cu′ ≡ d (mod N). Quindi U_p conserva M_k(Γ₀(N), χ) e M_k(G(625)). Più il controllo N.
- **η-quoziente** (punto 6): Ono04, Thm 1.64 (Gordon–Hughes, Newman) e 1.65 (Ligozat), letti nella riproduzione
  di Allen–Anderson–Hamakiotes–Oltsik–Swisher (arXiv:1901.10511, Thm 1.2 e 1.4). Copre il caso.

Esito (d): **il passo di modularità regge**; nessuna ipotesi resta senza copertura (U₅ con prova diretta). Correzioni
al testo: aμ e fonti per Weil, prova di U₅, fonte per l'η-quoziente, Stein Thm 5.8 accanto a DS05, Sturm con Brunault
Thm 1 e la riduzione per norma.
