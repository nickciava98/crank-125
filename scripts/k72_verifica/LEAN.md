# Riga 16 (e) — Lean: `s125_check`, `box_covers`, `lemmaN` (16/12/2026, giro 65)

Comando (cartella `lean`, Lean/Mathlib di `lakefile.toml`, Mathlib v4.36.0):

    lake build Crank.K125.S125Box Crank.K125.LemmaN Crank.K125.S125 && lake env lean Crank/K125/AxiomsC125.lean

Uscita completa in `lean_build.log`: «Build completed successfully (18255 jobs)», 10 min 20 s; nessun `sorry` nei tre file
(grep: 0) e nel log. Assiomi (`#print axioms`, file `Crank/K125/AxiomsC125.lean`):

- `Crank.K125.S125.s125_check` : propext, Classical.choice, Quot.sound, **`s125_check._native.native_decide.ax_1_1`**
- `Crank.K125.S125.a5_ok` : propext, Classical.choice, Quot.sound, **`a5_ok._native.native_decide.ax_1_1`**
- `Crank.K125.S125.box_covers` : propext, Classical.choice, Quot.sound (solo assiomi standard)
- `Crank.K125.LemmaN.lemmaN` : propext, Classical.choice, Quot.sound (solo assiomi standard)

I due `native_decide` restano e vanno dichiarati nel supplementare uno per uno: `s125_check` (le 16 coppie, K ≤ 623,
più il controllo di non vacuità a K < 30, K ≡ 0, 1) e `a5_ok` (a₅(L) per L ≤ 30 contro la formula nota: controllo
dell'enumerazione). Fiducia: il compilatore di Lean e l'esecuzione nativa, non il solo kernel.

Cosa NON è formalizzato (dal codice, non misurato): il legame fra `check = true` e l'enunciato matematico (che `cnt`
conti i 5-nuclei per taglia e Q, che `Wser` sia [q^K]VC) è nella docstring, non in un teorema; la riduzione e il passo
modulare non sono in Lean (come dice l'articolo).
