# A crank modulo 125 for the partitions

Code, certificates and Lean 4 proofs for the article

> Niccolò Ciavarella, *A crank modulo 125 for the partitions, and its transfer to the Fibonacci–partition gap*, 2026.

The main theorem gives a statistic on the partitions of n, for n ≡ 74, 99, 124 (mod 125), that takes each of its 125
values on exactly p(n)/125 partitions and refines Garvan's crank modulo 25. A transfer theorem carries it to the
F(n+1) − p(n) compositions of n into parts 1 and 2 that are not partitions, for n ≡ 124 (mod 125).

## Contents

| Folder | What it holds |
|---|---|
| `lean-pi/` | Lean proof of the crank modulo 125 (`TA.C125`) |
| `lean/` | Lean proof of the transfer theorem and of the cranks modulo 5, 7 and 11; certificates for the modulus 125 |
| `lean-gap/` | Lean proof of the crank modulo 125 on the gap (`Gap.gap125`), built on the two projects above |
| `lean-l15/` | Lean proof of a computational result on linear statistics |
| `scripts/` | Python, C and PARI/GP programs, with their recorded outputs |
| `toolkit/` | Shared Python library (abacus, cores, quotients, theta series) |
| `SUPPLEMENTARY.md` | Statement-by-statement index: which program or Lean file supports each result, with SHA-256 of the outputs |

## Checking the main theorem

Install [elan](https://github.com/leanprover/elan). The projects use Lean 4.36.0 and Mathlib v4.36.0.

```sh
cd lean-pi
lake exe cache get
lake build Pi Pi.C125Axioms
```

The last target prints the axioms of `TA.C125`: `propext`, `Classical.choice`, `Quot.sound` and ten `native_decide`
certificates for theta identities, for which the compiler is trusted. There is no `sorry` in any of the four projects.

Corollary on the gap (it also compiles the part of `lean/` that it needs):

```sh
cd lean-gap
lake exe cache get
lake build Gap
lake env lean Gap/Main.lean
```

The full `lake build` of `lean/` takes several hours, because of large finite checks that the main theorem does not use.

## Running the programs

Python 3 with NumPy; some searches also need SciPy or [PARI/GP](https://pari.math.u-bordeaux.fr) (`gp` on the path).
C programs compile with `cc -O2 -pthread -o name name.c`. To see the rule at work on every partition of 74:

```sh
python3 toolkit/crank125.py 74      # about three minutes
```

Folders `kNN` in `scripts/` follow the order in which the work was done; names ending in `_indipendente` are second
implementations written from the definitions alone. Several comments and file names are in Italian; `SUPPLEMENTARY.md`
has an English index of the names. The file `H74.bin` (161 MB) is not included and is produced by `scripts/k39.c`.

## Use of artificial intelligence

The work was done with neural-network language models inside a research pipeline designed and supervised by the author.
The article describes how the models were used and how the results were checked.

## Licence and citation

Apache License 2.0, see `LICENSE`. Citation data are in `CITATION.cff`. An archived copy is on Zenodo,
[doi:10.5281/zenodo.25764926](https://doi.org/10.5281/zenodo.25764926).
