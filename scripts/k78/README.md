# k78 — riga 7: forma chiusa della serie di C125 (giro 70, 17/12/2026)

**Etichetta: congettura, verificata numericamente.** Non è una dimostrazione.

Notazione dell'articolo (prova di C125, passi 3–5): V_{α,j}(q) = Σ_M [q^{5M+4}](A_α B_j) q^M, con A_α la serie dei
5-nuclei pesata da ω^{αQ(c)} e B_j la serie di Lambert di ψ_j; E(q) = ∏(1 − q^n). C125 dice che [q^K] V/E = 0 per
K ≡ 2, 3, 4 (mod 5), ed è dimostrato con il passo modulare (bound di Sturm su G(625)) più il controllo finito.

**Identità osservata.** Per tutte le 16 coppie (α, j) ∈ (ℤ/5)* × (ℤ/5)*

    V_{α,j}(q) / E(q) = E(q^5)^5 · ( W0 · G(q^5) + W1 · q · H(q^5) ),

con G(q) = ∏_{n ≡ ±1 (5)} (1 − q^n)^{-1} e H(q) = ∏_{n ≡ ±2 (5)} (1 − q^n)^{-1} (le funzioni di Rogers–Ramanujan),
W0 = [q^0] V/E e W1 = [q^1] V/E costanti di ℤ[ω]. Le costanti dipendono solo da α e da ±j (base 1, ω, ω², ω³):

| (α, j) | W0 | W1 |
|---|---|---|
| (1, ±1) | [2, 1, 1, 3] | [−4, −2, −1, −4] |
| (1, ±2) | [1, 3, 0, −2] | [4, 2, 2, 1] |
| (2, ±1) | [1, −2, 3, 0] | [2, −1, 0, −2] |
| (2, ±2) | [1, 2, 0, −1] | [−3, −3, −1, 1] |
| (3, ±1) | [3, 2, 2, 5] | [3, 1, −1, 1] |
| (3, ±2) | [−1, −2, −3, −2] | [0, 3, 4, 2] |
| (4, ±1) | [1, −1, 2, 0] | [−2, 2, −2, 1] |
| (4, ±2) | [−2, −3, −5, −3] | [2, −2, −1, 0] |

**Cosa dà.** La parte K ≡ 2, 3, 4 di C125 è il fatto che il secondo membro ha solo esponenti ≡ 0, 1 (mod 5). In più
dice come si distribuiscono le classi a K ≡ 0, 1: [q^{5m}] V/E = W0 · [q^m] E^5 G e [q^{5m+1}] V/E = W1 · [q^m] E^5 H,
cioè lo scarto fra le classi è un multiplo intero di una costante fissa. È dello stesso tipo della 5-dissezione della
funzione generatrice del crank di Garvan (1988), dove compaiono le stesse G e H.

**Verifica.**
- `w_struct.py 60`: le componenti 0 e 1 di V/E sono proporzionali, con le stesse serie razionali per 6 coppie;
- `f_eta.py 250`: le due serie sono prodotti con esponenti periodici di periodo 5, cioè E^5 G ed E^5 H;
- `rr_identity.py N α j`: controllo esatto in ℤ[ω] di tutti i coefficienti fino a q^N.
  - N = 150, tutte le 16 coppie: 0 discordanze (`rr_150_a*.txt`);
  - N = 400 per 4 coppie (una per ogni α): 0 discordanze (`rr_400.txt`);
  - N = 650 (oltre il bound 625 del passo 4 dell'articolo) per tutte le 16 coppie: 0 discordanze (`rr_650.txt`, 17/12).

**Prova.** Giro 71: ridotta al Lemma A dei 5-nuclei più l'identità di Kronecker (`k79/README.md`, Proposizione R).
Prima: Il secondo membro è una forma modulare dello stesso tipo, quindi un bound di Sturm darebbe una
prova, ma di nuovo assistita dal calcolo e fuori da Lean. Una prova elementare (dissezione di A_α B_j come quella di
Garvan per il crank) renderebbe C125 formalizzabile: è il passo che resta per la riga 7.
