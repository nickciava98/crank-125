# Definizioni per una verifica indipendente del Teorema CA₂₅ (t = 25, z = 25)

n = 25K + 24, K ≥ 0. Parole, tagli, code, parole ordinate, Ψ, E_n: come in `a05_DEFINIZIONI_CA.md` punti 1-2
(parole su {1, 2}; w = 1^a 2 1^{t_1} … 2 1^{t_r} ordinata se t_1 ≤ … ≤ t_r; Ψ(w) = partizione con a parti 1 e le parti
t_i + 2).

1. **Blocchi.** B_j = celle 25j+1..25j+24 (j = 0..K), libero se w si taglia dopo 25j e dopo 25j+24. F(w), L = min,
   R = max. Nessun segmento. Pezzi = blocchi di G = {L, R}. Cella = parole ottenute rifacendo la sottoparola di ogni
   pezzo con una qualunque parola di somma 24 (75 025 scelte per pezzo). m = |C|/25 (3001 o 225 150 025).
2. **Fatto da controllare (Lemma B, z = 25).** Rifare un blocco libero con un'altra parola di somma 24 non cambia F(w).
3. **5-nucleo come vettore.** Per λ = (λ_1 ≥ … ≥ λ_ℓ) scegli M ≥ ℓ multiplo di 5 (M ≥ 5), λ_i = 0 per i > ℓ, e i
   numeri β_i = λ_i + M − i (i = 1..M). c_r = #{i : β_i ≡ r mod 5} − M/5 (r = 0..4); Σ c_r = 0 e non dipende da M.
   Il 5-quoziente: per ogni r, i valori ⌊β/5⌋ dei β ≡ r in ordine decrescente b_1 > b_2 > … > b_k danno la partizione
   Q_r = (b_j − (k − j))_{j}, parti positive; |Q| = Σ_r |Q_r|. Vale |λ| = |nucleo| + 5|Q|.
4. **κ.** Siano V_0 = (1,−1,0,0,0), V_1 = (0,1,−1,0,0), V_2 = (0,0,1,−1,0), V_3 = (0,0,0,1,−1), V_4 = (1,1,0,−1,−1).
   Ogni vettore c come sopra si scrive c = Σ α_i V_i con Σ α_i = 1, α intero (unico). κ(c) = Σ_i i·α_i mod 5.
   β(c) = Σ α′_i V_i con α′ = (α_4, α_0, α_1, α_2, α_3): ruota κ di 1 e conserva la taglia del nucleo.
5. **θ.** Per μ = (μ_0..μ_4) con Σ μ = 0: θ(μ) = (μ1+2μ2+2μ4+1, −μ1−μ2+μ3+μ4+1, 2μ1+μ2+2μ3, −2μ2−2μ3−μ4−1,
   −2μ1−μ3−2μ4−1). Per un vettore c di un nucleo di taglia ≡ 4 (mod 5) sia c′ = β^r(c) con il primo r ≥ 0 per cui
   κ(c′) = 4; allora c′ = θ(μ) per un unico μ intero con Σ μ = 0: μ = L(c).
6. **σ₂₅.** Per λ ⊢ 25K + 24: c, Q come sopra. Se |Q| ≢ 0 (mod 5), e₂ = Σ_r r·|Q_r| mod 5; altrimenti e₂ = κ(L(c)).
   σ₂₅(λ) = 5κ(c) + e₂ ∈ {0..24}.
7. **s.** Nella cella C, V = multinsieme dei σ₂₅(Ψ(y)) sulle ordinate y. Comp = {0^m..24^m} − V in ordine crescente; le
   non ordinate in ordine crescente di chiave (tupla delle sottoparole dei pezzi, lessicografico con '1' < '2')
   ricevono nell'ordine i valori di Comp.

**Da produrre.**
- (a) Classi di σ₂₅ su tutte le partizioni di n = 24, 49, 74 (devono essere 25 uguali: va riportato se no).
- (b) Fra le parole di somma 24: quante sono ordinate; quante hanno le code non decrescenti tranne eventualmente
  l'ultima (cioè t_1 ≤ … ≤ t_{r−1}, nessun vincolo su t_r), contando anche le parole con r ≤ 1.
- (c) n = 49 e n = 74: per ogni partizione λ, la cella di Φ(λ) (Φ = parola ordinata di λ); numero di celle che
  contengono ordinate, massimo di ordinate in una cella e confronto con m (nessuna cella oltre m?).
- (d) Lemma B a z = 25: su almeno 10⁶ parole casuali di W_49 e W_74 (seme fisso), per ogni blocco libero e un
  riempimento casuale, F invariato? Riporta il numero di controlli e di fallimenti.
- (e) n = 24: le classi di s su E_24 (qui K = 0, una cella sola = W_24); devono valere c(24)/25 = (75025 − 1575)/25.
- (f) n = 49, solo le celle che contengono almeno un'ordinata (le altre sono bilanciate per costruzione): per ognuna
  i conteggi di Comp, e la somma su tutte delle frequenze di ogni residuo; confronta con F(50)/25 − #σ₂₅^{-1}(i) meno
  il contributo delle celle senza ordinate (che dà |C|/25 a ogni residuo). Riporta se la classe di ogni residuo su E_49
  risulta (F(50) − p(49))/25.
