# V20 — verifica indipendente del Teorema M (un crank lineare mod 25 per p(25k+24))

Leggi solo questo file. Non aprire `scripts/k56/`, `toolkit/`, `ramo-F/`, `preprint/`, `pubblicazione/`.

## Definizioni
- λ partizione di n; il suo 5-nucleo e il 5-quoziente (λ_0, …, λ_4) dall'abaco: B = numero di perle multiplo di 5
  e ≥ ℓ(λ), β_i = λ_i + B − i (i = 1..B), filo r = perle con β ≡ r (mod 5). La taglia |λ_r| del componente r è
  Σ_j (p_j − (k − j)) se le posizioni ⌊β/5⌋ sul filo sono p_1 > … > p_k. Vale |λ| = |nucleo| + 5 Σ_r |λ_r|.
- vettore r: r_k = #{celle (i, j) del diagramma con j − i ≡ k (mod 5)}; crank di GKS: c(λ) = r_1 + 2r_2 − 2r_3 − r_4 (mod 5).
- per b ∈ (ℤ/5)⁵: S_b(λ) = Σ_r b_r |λ_r| (mod 5).

## Enunciato da verificare
(a) S_b è equidistribuita mod 5 su tutte le partizioni di n, **per ogni** n ≡ 24 (mod 25), se e solo se il multinsieme
{b_0, …, b_4} è uno dei 16:
{0,1,1,2,3} {0,1,1,3,4} {0,1,2,2,3} {0,1,2,2,4} {0,1,2,4,4} {0,1,3,3,4} {0,2,3,3,4} {0,2,3,4,4}
{1,1,2,2,4} {1,1,2,3,3} {1,1,2,4,4} {1,1,3,4,4} {1,2,2,3,3} {1,3,3,4,4} {2,2,3,3,4} {2,2,3,4,4}
(720 vettori b in tutto).
(b) Per questi b la coppia (c(λ), S_b(λ)) prende ognuno dei 25 valori di (ℤ/5)² esattamente p(n)/25 volte.

## Prova proposta (da controllare passo per passo, e dire se regge)
1. Σ_λ y^{S_b} x^{|λ|} = C(x)·Π_r P(y^{b_r} x⁵), C = E(x⁵)⁵/E(x) (5-nuclei), P = 1/E, E(x) = Π(1 − x^k).
2. Per n = 5N + 4 contano i nuclei di taglia ≡ 4 (mod 5) e a₅(5j + 4) = 5a₅(j); quindi
   Σ_{λ⊢n} ω^{S_b} = 5[x^N] F, F = E(x⁵)⁵ / (E(x) Π_r E(ω^{b_r} x)).
3. 5-dissezione E(q) = E(q²⁵)(R(q⁵)⁻¹ − q − q²R(q⁵)), R(q) = Π(1−q^{5n−1})(1−q^{5n−4})/((1−q^{5n−2})(1−q^{5n−3})):
   con q = ω^b x, E(ω^b x) = E(x²⁵)R(x⁵)⁻¹ g(ω^b z), z = xR(x⁵), g(z) = 1 − z − z².
4. Π_{b=0}^{4} g(ω^b z) = 1 − 11z⁵ − z¹⁰; con M′ = {b_r} + {0}, molteplicità e′_b, K = max e′_b:
   F = (serie in x⁵) · N(z)/(1 − 11z⁵ − z¹⁰)^K, N(z) = Π_b g(ω^b z)^{K − e′_b}.
5. La parte di F con esponenti ≡ 4 (mod 5) si annulla sse tutti i coefficienti di N in grado ≡ 4 (mod 5) sono 0 in ℚ(ω).

## Che cosa fare
1. Enumerazione diretta a n = 24 e 49 (e 74 se ci stai in tempo, 7 089 500 partizioni, meglio in C): per ogni b ∈ (ℤ/5)⁵
   l'uniformità di S_b; l'elenco dei multinsiemi buoni; il controllo (b) sulle 25 classi per almeno b = (1,1,2,2,4) e
   b = (0,1,1,2,3) e per tutti i 720 se è facile.
2. Funzione generatrice esatta (interi) per ogni n ≡ 24 (mod 25) fino ad almeno 524: elenco dei multinsiemi buoni.
3. Il criterio finito del punto 5 calcolato per tutti i 126 multinsiemi, e l'identità del punto 4.
4. La 5-dissezione del punto 3 controllata in interi fino a q²⁰⁰ almeno.
5. Lettura critica della prova: ogni passo regge? In particolare il passo 2 (a₅(5j+4) = 5a₅(j)), il passo 5 (il «solo se»)
   e la parte (b) (indipendenza del crank di GKS dal quoziente).

Codice in `scripts/k57_indipendente/`, `python3` (numpy) o C; al più 2 core. Esito per punto
(CONFERMATO / NON CONFERMATO con i numeri, e le obiezioni alla prova) in `scripts/k57_indipendente/USCITA.txt`.
