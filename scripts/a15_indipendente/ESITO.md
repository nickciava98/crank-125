# Verifica indipendente del Teorema N (a15)

Fonte unica: `a15_DEFINIZIONI_N.md`. Nessun altro file di `ricerca-crank` è stato letto. Codice scritto da zero
in questa cartella, Python `python3`, data 09/12/2026.

## Esiti

| # | Affermazione | Esito | Numeri |
|---|---|---|---|
| 1 | celle non valide per n = 9, 14, 19, 24, 29 | **confermata** | 3, 2, 0, 0, 0 (celle totali 7, 46, 357, 3325, 34448) |
| 2 | classi di s su E_n, n = 19, 24, 29 | **confermata** | 1255×5 (c=6275), 14690×5 (c=73450), 165495×5 (c=827475) |
| 3a | K sulle ordinate = crank della partizione ordinata | **confermata** | 0 discordanze per ogni n = 9..29 |
| 3b | K sulle ordinate a classi uguali, n = 9..29 | **confermata nella lettura n ≡ 4 (mod 5)** | n=9: 6×5, 14: 27×5, 19: 98×5, 24: 315×5, 29: 913×5 |
| 4 | ogni cella valida per ogni n = 5k+4 ≥ 19 | **confermata** (argomento finito) | 10928 stati raggiungibili, 757 stati finali con n ≥ 19, 0 non validi |

## Ambiguità e letture scelte

- **3b, «n = 9, …, 29».** Letta come n = 9, 14, 19, 24, 29 (il contesto è n = 5k+4). Sugli altri n le classi
  **non** sono uguali, ad esempio n = 10: [20, 8, 3, 3, 8]; tabella completa in `out_claim3.txt`. Le parole ordinate
  di W_n sono in biiezione con le partizioni di n (|ordinate| = p(n): 30, 42, 56, …), quindi 3b è l'analogo di
  5 | p(5k+4).
- **3a** è immediata dalla definizione: per w ordinata μ = (t_r+2 ≥ … ≥ t_1+2 ≥ 1 … 1) è già non crescente, quindi
  coincide con λ. Il controllo numerico lo conferma.
- **Celle con |G| = 0** non esistono: se B_0 non è libero c'è un domino sulle celle 4-5, quindi c'è un taglio dopo
  5, e così via fino a B_k, che a quel punto è libero. Il controllo per forza bruta lo conferma (ogni cella ha
  esattamente 5 o 25 membri, con chiavi distinte).
- **La cella è ben definita**: cambiare i riempimenti dei blocchi di G non tocca i tagli in 5j e 5j+4 degli altri
  blocchi, quindi G è lo stesso per tutti i membri e le celle partizionano W_n (verificato per forza bruta).
- **Ordine lessicografico della chiave**: ordine delle tuple di indici (indice in L, poi indice in R).
- **E_n**: le non ordinate; le classi di s si contano su E_n anche se s è definita su tutta W_n.

## Argomento finito per la 4 (`automaton.py prove`)

**Lettura da destra.** Contando le celle consumate da destra, con n = 5k+4 il blocco B_j occupa le posizioni
5(k−j) … 5(k−j)+3: la griglia dei blocchi dipende solo dal consumato mod 5, non da n. Una cella si descrive come una
*sagoma* letta da destra: suffisso S, segnaposto X_R (blocco R), parte centrale M, segnaposto X_L (blocco L),
prefisso P; con |G| = 1 manca M e c'è un solo X. Le sagome si generano con un automa deterministico sull'alfabeto
{1, 2, X_R, X_R-singolo, X_L}; ogni cella di ogni n ha esattamente un cammino:
- fase 0 (S): un blocco attraversato con le lettere e libero (atterraggio su 5q e su 5q+4) è rifiutato, perché R è
  il **primo** blocco libero da destra; X_R si può mettere solo su un atterraggio a 5q;
- fase 1 (M): lettere libere; X_L su un atterraggio a 5q;
- fase 2 (P): un blocco libero attraversato è rifiutato (L è il **minimo**), compreso B_0;
- fine: fase 2 e consumato ≡ 4 (mod 5), contatore di somma troncato a 19 per imporre n ≥ 19.

**Stato di un membro** (automa di K e di Λ letti da destra): i = parti di μ emesse mod 5; S = Σ p(μ_i − i) mod 5;
c = corsa corrente di 1 (esatta fino a 4, poi 5 + resto mod 5); v = min(ultimo t completato, 4) (4 iniziale). A
ogni 2: t = corsa; se v < 4 e min(t, 4) > v il membro esce da Λ; altrimenti i += 1, S += p(t+2−i). Alla fine la
corsa pendente sono gli a uni iniziali: K = S + Σ_{j=1..a} p(1−i−j) − Σ_{q<ℓ} p(q), con ℓ = i + a, e tutto dipende
solo da a mod 5 e ℓ mod 5 perché p ha periodo 5 e somma 0 sul periodo (0+1+4+4+1 = 10).

**Stato della cella**: (fase, consumato mod 5, flag «atterrato sull'ultimo multiplo di 5», contatore troncato, membri).
In fase 0 un solo membro; a X_R si sdoppia nei 5 riempimenti (letti al rovescio); a X_L ciascuno nei 5: 25 membri.

**Quoziente e perché è esatto.** Due riduzioni, ciascuna commuta con le transizioni e conserva la validità:
1. un membro uscito da Λ diventa un simbolo DEAD assorbente: V_C usa solo i K dei membri in Λ, e l'uscita da Λ è
   definitiva (una discesa vietata resta nella parola);
2. i membri si tengono come **multinsieme**, a meno di una **traslazione comune di S**: le transizioni agiscono su
   ogni membro allo stesso modo e l'incremento di S non dipende da S, quindi traslare tutti gli S di d commuta con
   ogni passo; la validità («ogni residuo al più m volte in V_C») è invariante per permutazione dei membri e per
   traslazione comune dei residui. Il rappresentante è il minimo sulle 5 traslazioni della tupla ordinata.

Il contatore troncato non entra nelle transizioni, serve solo alla condizione finale n ≥ 19. Quindi ogni cella di
ogni n = 5k+4 ≥ 19 corrisponde a uno stato finale raggiungibile del grafo finito, e la sua validità è decisa da
quello stato.

**Visita completa** (BFS): **10928 stati raggiungibili** (fase 0: 117, fase 1: 3605, fase 2: 7206, di cui 670 con
m = 1 e 6536 con m = 5), **757 stati finali con n ≥ 19, nessuno non valido**. Controllo di sensibilità: la stessa
visita senza il vincolo n ≥ 19 trova 5 stati finali non validi, tutti con consumato 9 o 14, come la 1.

**Controllo contro la definizione per forza bruta** (`crosscheck.py 24`):
- automa del membro contro K e Λ diretti su tutte le 196416 parole di W_1 … W_24: 0 discordanze;
- per n = 4, 9, 14, 19, 24 l'istogramma delle firme delle celle (m, |C ∩ Λ|, profilo dei conteggi di V_C), calcolato
  dall'automa con contatore esatto e moltiplicità, coincide con quello della forza bruta;
- `automaton.py count 29`: celle e celle non valide per n esatto (7/3, 46/2, 357/0, 3325/0, 34448/0) coincidono
  con la forza bruta fino a n = 29.

## Comandi per rilanciare

Dalla cartella `a15_indipendente/`:

```
python3 brute.py 9 14 19 24 > out_brute_9_24.txt   # affermazioni 1, 2, 3 (n ≡ 4)
python3 brute.py 29 > out_brute_29.txt             # ~1 min
python3 claim3_all.py > out_claim3.txt             # 3 per ogni n = 9..29
python3 crosscheck.py 24 > out_crosscheck_24.txt   # automa vs forza bruta
python3 automaton.py count 29 > out_count_29.txt
python3 automaton.py prove > out_prove.txt         # affermazione 4
```

## Impronte sha256

```
448784755de56ea87f73a77fa067f9cdc7a3cc506b2a170f5eb6f75652b805ea  out_brute_29.txt
96e27daefed3e79b8db9a57c0dac1d824fb78f0da7d3eaa4cfd3e647cf043c7e  out_brute_9_24.txt
72264874ed0a5417282575e2d2804b72449e49a07e453df839c5da0eb0f0bc3f  out_claim3.txt
b098f54ef327cd1d54635f6cb2a3cbc0557a79e5b9be54dfb3a7ca61c30e8f10  out_count_29.txt
8f91a07f91f6a0a5b718d68e97b83496696c89f9674bff4601d73076c4f5776e  out_crosscheck_24.txt
297d71a448e115021270ffb7bd12407f3ac50a15bb2820122ee5f6531997e891  out_prove.txt
9e8d99fa4e65a10dec1ba92d683b87241b36a853381bc26d871b91a57c8f8dde  automaton.py
b9514288654c8ba1430762f07dede5891c40b1fe0713b2b876ba7aa876614d38  brute.py
1b3e64b32e2b06600654b4be8ae12525ba74af8d83ef06ecdae19b12d566d8bf  claim3_all.py
bff29fa95bc1fa96a18de594ab49253c2e9e45e6390471639b69e3843f03b4ed  common.py
09180896b4f3be87b263f29e6ad93e4be12d84f82e35a9ed40408db3356de8c4  crosscheck.py
```
