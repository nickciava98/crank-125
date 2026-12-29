# Definizioni per la verifica indipendente del Teorema N (solo definizioni, nessun codice)

**Parole.** W_n = parole nelle lettere 1 e 2 con somma n (composizioni di n in parti 1 e 2). Una parola è una
piastrellatura delle celle 1..n (1 = quadrato, 2 = domino). La parola *si taglia dopo la cella c* se c è una somma
prefissa (0 e n compresi).

**Code.** w = 1^a 2 1^{t_1} 2 1^{t_2} ⋯ 2 1^{t_r}; a = 1 iniziali, τ(w) = (t_1, …, t_r). w è *ordinata* se
t_1 ≤ ⋯ ≤ t_r. E_n = parole non ordinate di W_n.

**Crank K.** Le parti di w nell'ordine della parola rovesciata: μ = (t_r + 2, t_{r−1} + 2, …, t_1 + 2, 1, 1, …, 1)
con a parti 1 in fondo; ℓ = r + a. K(w) = Σ_{i=1}^{ℓ} (p(μ_i − i) − p(i − 1)) mod 5 con p(x) = (x − 2)² mod 5.

**Λ.** w ∈ Λ se non esiste i con t_i > t_{i+1} e t_{i+1} < 4.

**Blocchi e celle.** n = 5k + 4. Per j = 0..k il blocco B_j = celle 5j+1..5j+4 è *libero* in w se w si taglia dopo
5j e dopo 5j+4; allora le celle del blocco sono coperte da una sottoparola di somma 4 (il riempimento), una fra
f_0 = 1111, f_1 = 112, f_2 = 121, f_3 = 211, f_4 = 22. L = minimo e R = massimo dei blocchi liberi; G = {L, R}.
La *cella* di w è l'insieme delle 5^{|G|} parole che si ottengono sostituendo i riempimenti dei blocchi di G in tutti
i modi. La *chiave* di un membro è la tupla degli indici dei suoi riempimenti nei blocchi di G, in ordine di blocco.

**Statistica.** Per una cella C di 5m parole (m = 1 o 5) sia V_C il multinsieme dei K(y), y ∈ C ∩ Λ. C è *valida*
se ogni residuo compare in V_C al più m volte. Se x ∈ Λ, s(x) = K(x). Se x ∉ Λ: le parole di C ∖ Λ in ordine
lessicografico crescente di chiave ricevono, in ordine crescente, i valori del multinsieme {0^m,1^m,2^m,3^m,4^m} − V_C;
s(x) è il valore ricevuto da x.

**Affermazioni da controllare.**
1. Numero di celle non valide per n = 9, 14, 19, 24, 29 (atteso: 3, 2, 0, 0, 0).
2. Classi di s su E_n per n = 19, 24, 29 (atteso: c(n)/5 ciascuna, c(n) = |E_n|).
3. K(w) per w ordinata coincide con Σ (p(λ_i − i) − p(i − 1)) sulle parti λ_1 ≥ λ_2 ≥ … della partizione con parti
   a volte 1 e t_i + 2; e K sulle ordinate di W_n ha classi uguali per n = 9, …, 29.
4. (Più impegnativo.) Per ogni n = 5k + 4 ≥ 19 ogni cella è valida. Va controllato con un argomento finito vostro
   (per esempio un automa che legge la parola e calcola i dati della cella, con un quoziente che conservi la validità
   e una visita completa degli stati raggiungibili), non con un controllo su n fino a un limite.
