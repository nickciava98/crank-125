# Definizioni per la verifica indipendente — riga 4, automi additivi (12/12/2026 notte)

Questo file è tutto ciò che il verificatore legge. Non leggere il codice in `scripts/k0*`, `k1*`,
né le note dei rami. Scrivi tutto da zero in `scripts/k18_indipendente/` e riporta i numeri in
`k18_indipendente/USCITA.txt`. Usa al massimo 1 core alla volta (la macchina è occupata da un altro calcolo).

## Oggetti
- W_n: parole sull'alfabeto {1, 2} con somma delle lettere n (|W_n| = F(n+1), Fibonacci con F(1) = F(2) = 1).
- Parole *ordinate*: 1^{a} (2 1^{t_1}) (2 1^{t_2}) ⋯ (2 1^{t_k}) con a ≥ 0, k ≥ 0, 0 ≤ t_1 ≤ t_2 ≤ ⋯ ≤ t_k
  (sono p(n), una per partizione di n). E_n = W_n meno le ordinate, |E_n| = F(n+1) − p(n).
- Automa additivo con s stati: stati 0..s−1, stato iniziale 0, δ: stati × {1, 2} → stati, pesi a(q, x) ∈ ℤ/5 e peso
  finale f(q) ∈ ℤ/5. La parola w = x_1 ⋯ x_m si legge da sinistra: q_0 = 0, q_i = δ(q_{i−1}, x_i);
  stat(w) = Σ_i a(q_{i−1}, x_i) + f(q_m) (mod 5).
- stat è *equidistribuita mod 5* su E_n se le 5 classi hanno la stessa taglia.

## Affermazione V9
(a) Per s = 1, 2, 3, 4 e n = 124: per **ogni** δ, ogni a, ogni f, stat non è equidistribuita mod 5 su E_124.
(b) Per s = 2 e n = 9: il numero di triple (δ, a, f) con stat equidistribuita su E_9, contando ogni δ ∈ {0,1}^{4}
    (16 tabelle) e ogni (a, f) ∈ (ℤ/5)^4 × (ℤ/5)^2, è un numero N_9 da riportare; per la sola tabella
    δ(0,1) = 1, δ(0,2) = 1, δ(1,1) = 1, δ(1,2) = 0 si attende 500.
(c) Per s = 5 a n = 124, lo stesso di (a) su un campione di almeno 50 tabelle δ scelte a caso fra quelle con tutti gli
    stati raggiungibili da 0 (riporta il seme).
Nota: l'enumerazione ingenua di (a) per s = 4 ha 4^8 · 5^{12} casi; serve un'idea per ridurla (da trovare e
dimostrare da te; verificala contro la forza bruta su n piccoli prima di usarla). Uno zero in un campo finito è solo
un candidato: conferma o scarta con un secondo primo o con aritmetica esatta in ℤ[ζ_5].
