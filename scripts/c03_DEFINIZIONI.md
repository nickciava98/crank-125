# Definizioni della statistica s (per un'implementazione indipendente)

Sia n = 5k + 4 con k ≥ 1.

1. **Parole.** W_n è l'insieme delle parole w sull'alfabeto {1, 2} con somma delle lettere uguale a n. Una parola è una
   piastrellatura delle celle 1..n: la lettera in posizione i copre le celle p+1..p+w_i, dove p è la somma delle lettere
   precedenti. Si dice che w *si taglia dopo la cella c* (0 ≤ c ≤ n) se c è una somma prefissa di w (0 e n lo sono sempre).

2. **Code e parole ordinate.** Scritta w = 1^a 2 1^{t_1} 2 1^{t_2} … 2 1^{t_r} (a ≥ 0 uni iniziali, r ≥ 0 lettere 2,
   t_i ≥ 0 uni dopo l'i-esimo 2), le code sono t_1, …, t_r. w è *ordinata* se t_1 ≤ t_2 ≤ … ≤ t_r (ogni parola con r ≤ 1
   è ordinata). E_n = parole di W_n non ordinate.

3. **Partizione Ψ e rank.** Per w ordinata, Ψ(w) è la partizione di n con a parti uguali a 1 e le r parti t_i + 2.
   Il rank di Dyson di una partizione è (parte massima) − (numero di parti). Si usa rank(Ψ(w)) mod 5, in {0,…,4}.

4. **Blocchi liberi.** Per j = 0..k il blocco B_j è l'insieme delle celle 5j+1..5j+4. B_j è *libero* in w se w si taglia
   dopo la cella 5j e dopo la cella 5j+4. F(w) = {j : B_j libero} (non è mai vuoto). Il *riempimento* di un blocco libero
   è la sottoparola che copre esattamente le sue 4 celle: una delle cinque parole, con indice,
   0 = 1111, 1 = 112, 2 = 121, 3 = 211, 4 = 22.
   *Rifare* un blocco libero j con l'indice f significa sostituire il suo riempimento con la parola di indice f.

5. **Celle.** Sia G(w) = {min F(w), max F(w)} (uno o due indici). La cella di w è l'insieme delle 5^{|G|} parole ottenute
   da w rifacendo i blocchi di G con tutti gli indici possibili (gli altri blocchi e il resto della parola restano
   uguali). Ogni membro della cella ha una *chiave*: la tupla degli indici dei riempimenti dei blocchi di G, in ordine di
   blocco crescente (una tupla di lunghezza 1 o 2).
   Fatto da usare senza dimostrarlo: le celle partizionano W_n e tutti i membri di una cella hanno lo stesso G.

6. **Fusioni.** Alcune celle a un solo blocco si uniscono a due a due in una cella di 10 parole:
   - k = 1 (n = 9): la cella della parola 11112111 si unisce alla cella della parola 2121111;
   - k ≥ 2: per (P, L) ∈ {("", 0), ("1112", 1), ("122", 1)} la cella della parola  P·1111·(2111)^{k−L}  si unisce alla
     cella della parola  P·1111·221·(2111)^{k−L−1}  (qui x^m è x ripetuta m volte e · è la concatenazione).
   Nella cella fusa la chiave di un membro è (i, f): i = 0 se viene dalla prima delle due celle, i = 1 se dalla seconda,
   f l'indice del riempimento del suo unico blocco di G.

7. **La statistica s.** Sia C una cella (eventualmente fusa) di 5m parole (m = 1, 2 o 5). Sia V il multinsieme dei valori
   rank(Ψ(y)) mod 5 sulle parole ordinate y ∈ C. Si sa (non va dimostrato, ma va controllato: se fallisce, segnalalo)
   che ogni residuo compare in V al più m volte. Sia Comp il multinsieme che contiene ogni residuo 0..4 esattamente m
   volte, meno V, scritto in ordine crescente. Le parole non ordinate di C, in ordine crescente di chiave (tuple
   confrontate lessicograficamente), ricevono nell'ordine i valori di Comp: quello è s(x).

8. **Cosa va prodotto.** Per n = 9, 14, 19, 24, 29, 34:
   - le classi: quante parole x ∈ E_n hanno s(x) = 0, 1, 2, 3, 4;
   - un'impronta: elencate le parole di W_n in ordine lessicografico con '1' < '2', per ogni parola non ordinata x la riga
     "x s(x)\n" (parola, uno spazio, la cifra, a capo, senza altri spazi); lo sha256 esadecimale della concatenazione di
     tutte queste righe, in quell'ordine.
