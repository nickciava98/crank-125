# Definizioni della statistica s_t a celle (t = 7, 11) — per un'implementazione indipendente

Parametri: t = 7 con z = 8, oppure t = 11 con z = 10. Si considera n = zK + (z − 1) con K ≥ 1 intero.

1. **Parole.** W_n è l'insieme delle parole w sull'alfabeto {1, 2} con somma delle lettere uguale a n. La lettera in
   posizione i copre le celle p+1..p+w_i, dove p è la somma delle lettere precedenti. w *si taglia dopo la cella c*
   (0 ≤ c ≤ n) se c è una somma prefissa di w (0 e n lo sono sempre).

2. **Code e parole ordinate.** Scritta w = 1^a 2 1^{t_1} 2 1^{t_2} … 2 1^{t_r} (a ≥ 0, r ≥ 0, t_i ≥ 0), w è *ordinata* se
   t_1 ≤ t_2 ≤ … ≤ t_r (ogni parola con r ≤ 1 è ordinata). E_n = parole di W_n non ordinate.
   Per w ordinata, Ψ(w) è la partizione di n con a parti uguali a 1 e le r parti t_i + 2.

3. **Crank di Andrews–Garvan.** Per una partizione λ sia ω(λ) il numero di parti uguali a 1 e μ(λ) il numero di parti
   strettamente maggiori di ω(λ). crank(λ) = parte massima se ω(λ) = 0, altrimenti μ(λ) − ω(λ). Si usa crank mod t,
   in {0, …, t−1}.

4. **Blocchi liberi.** Per j = 0..K il blocco B_j è l'insieme delle celle zj+1..zj+z−1 (z − 1 celle). B_j è *libero* in w
   se w si taglia dopo la cella zj e dopo la cella zj+z−1. F(w) = {j : B_j libero}; L = min F(w), R = max F(w)
   (F(w) non è mai vuoto: si può controllare e segnalare se succede).

5. **Segmenti.** Se L = R si usano anche dei *segmenti*:
   - il segmento sinistro, se L ≥ 1: le celle z(L−1)+1 .. z(L−1)+z−2 (z − 2 celle);
   - i segmenti destri d = 1, 2, per ogni d con L + d ≤ K: le celle z(L+d)+2 .. z(L+d)+z−1 (z − 2 celle).
   Se L < R non si usano segmenti.
   (Si può controllare, e va segnalato se fallisce, che ogni blocco di G e ogni segmento usato sia coperto esattamente
   da una sottoparola di w, cioè che w si tagli subito prima della sua prima cella e subito dopo la sua ultima.)

6. **Celle.** G = {L, R} (uno o due indici). I *pezzi* di w sono i blocchi di G e i segmenti del punto 5. La cella di w è
   l'insieme delle parole ottenute da w sostituendo la sottoparola che copre ciascun pezzo con una qualunque parola
   della stessa somma (z − 1 per un blocco, z − 2 per un segmento), indipendentemente per ogni pezzo; il resto della
   parola resta uguale. Fatto da usare senza dimostrarlo (ma si può controllare): le celle partizionano W_n, e tutti i
   membri di una cella hanno gli stessi L, R e gli stessi pezzi.
   La *chiave* di un membro è la tupla delle sottoparole dei pezzi, nell'ordine delle posizioni (da sinistra a
   destra); due chiavi si confrontano lessicograficamente fra tuple, e due sottoparole con l'ordine lessicografico
   delle stringhe con '1' < '2'.
   |C| è il prodotto, sui pezzi, di N(z − 1) per un blocco e N(z − 2) per un segmento, dove N(s) è il numero di parole
   di {1,2} di somma s (N(7) = 21, N(6) = 13, N(9) = 55, N(8) = 34). m = |C| / t (è intero).

7. **La statistica s.** Sia V il multinsieme dei valori crank(Ψ(y)) mod t sulle parole ordinate y della cella C.
   Si afferma (va controllato, e segnalato se fallisce) che il numero di parole ordinate di C è al più m; quindi ogni
   residuo compare in V al più m volte. Sia Comp il multinsieme con ogni residuo 0..t−1 esattamente m volte, meno V,
   scritto in ordine crescente. Le parole non ordinate di C, in ordine crescente di chiave, ricevono nell'ordine i
   valori di Comp: quello è s(x).

8. **Cosa va prodotto.**
   - Per t = 7, n = 23, 31, 39, 47 e per t = 11, n = 19, 29, 39: il numero di celle, il massimo su tutte le celle del
     rapporto (numero di parole ordinate)/m, e il numero di celle con più di m ordinate.
   - Le classi: quante parole x ∈ E_n hanno s(x) = 0, 1, …, t−1 (per t = 7 a n = 47 e per t = 11 a n = 39 le classi
     devono risultare uguali; per gli altri n si riportano e basta).
   - Per t = 7, n = 23, 31 e t = 11, n = 19, 29: un'impronta. Elencate le parole di W_n in ordine lessicografico con
     '1' < '2', per ogni parola non ordinata x la riga "x s(x)\n" (s(x) in decimale); lo sha256 esadecimale della
     concatenazione di tutte queste righe, in quell'ordine.
