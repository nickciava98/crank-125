# k58 — metodo CC per il livello t² del Teorema G (giro 57, 16/12/2026)

**Lemma CC (congruenze dei conteggi; dimostrato).** Sia t primo, n con t³ | p(n), e s = a·c + b·m una statistica del
Teorema G (c cariche del t-nucleo, a₀ = 0; m taglie dei componenti del t-quoziente). Scriviamo a = a⁰ + tα,
b = b⁰ + tβ con 0 ≤ a⁰, b⁰ < t, s⁰ = a⁰·c + b⁰·m (interi), s′ = α·c + β·m, così s = s⁰ + t·s′. Per v ∈ F_t sia
X_v = {λ : s⁰ ≡ v}, e e(λ) = ⌊(s⁰ mod t²)/t⌋. Se s è equidistribuita mod t² su P_n, allora per ogni v e ogni
k = 1, …, t − 1
  Σ_{λ∈X_v} (e(λ) + s′(λ))^k ≡ 0 (mod t).
*Prova.* Su X_v, s mod t² = v + t·((e + s′) mod t), quindi #{λ ∈ X_v : e + s′ ≡ u} = N_{v+tu} = p(n)/t² ≡ 0 (mod t),
e Σ_{X_v}(e + s′)^k ≡ Σ_u u^k N_{v+tu} ≡ 0. ∎ Per k = 1, 2 le condizioni sono L_v (affine in x = (α, β)) e Q_v
(quadratica in x); i coefficienti sono momenti di y = (c₁..c_{t−1}, m₀..m_{t−1}) mod t su X_v pesati con e, e^2, che
si calcolano esatti mod t: lato nucleo per enumerazione dei t-nuclei (`cmom.c`), lato quoziente per funzioni
generatrici in ℤ/t[y, z]/(z^{t²} − 1) (`cc_lift.py`). La forma polinomiale in (α, β) viene dalla linearità di s′:
tutti i t^{2t−1} sollevamenti di una coppia (a⁰, b⁰) si filtrano con un solo calcolo di momenti.

**Verifiche del metodo.**
- Momenti: uguali all'enumerazione diretta delle partizioni (t = 5, n = 24; t = 7, n = 30; `test_moments_out`).
- Risolutore strutturato (`ccstruct.py`): la parte quadratica vive su U = Σ_v col(Syy_v), di dimensione R; per ogni u ∈
  F_t^R le condizioni sono affini nel complemento. Uguale alla forza bruta su 40 sistemi casuali (`test_struct_out`).
- **Controllo positivo a 125** (t = 5, n = 124, livello 25): delle 480 910 coppie che k32/g3 trova nulle in un primo,
  le **480 000** vere (Teorema G, k06) soddisfano tutte le condizioni CC e le **910** che le violano sono esattamente i
  falsi zeri di F_P (`cc_control_5_124_out`); `exact_check.py` con due primi ridà 480 000 (`exact_ctrl25_out`).
- Struttura del filtro a 125 (`cc_5_124_out`): le condizioni affini sono vuote (S_y ≡ 0, S_e ≡ 0 su ogni cella, 2 860
  coppie su 2 860); le quadratiche eliminano per intero **2 680** coppie base su 2 860; sulle 180 restanti lasciano 5⁷
  (20 coppie) o 5⁸ (160 coppie) sollevamenti su 5⁹.
