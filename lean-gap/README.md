# lean-gap: Corollary 1.2 (a crank modulo 125 for the gap)

`Gap/Main.lean` joins the two Lean projects of the article:

- `TA.C125` (`../lean-pi`, Theorem C125 on Young diagrams), read on `Nat.Partition` through `Abacus.youngEquivPartition`
  (`Gap.F_equi`);
- the transfer theorem `Crank.TR.equi_pow` with `Crank.CA.sig_words` (`../lean`).

Main statements:

- `Gap.gap125`: for `n = 125K + 124`, `α, j ≢ 0 (mod 5)` and `i < 125`,
  `125 · #{x ∈ E_n : s_σ(x) = i} = F(n+1) − p(n)`, with `σ = enc ∘ crank₁₂₅ ∘ Ψ`;
- `Gap.E_len`: `|E_n| + p(n) = F(n+1)`;
- `Gap.dvd_gap`: `125 ∣ F(n+1) − p(n)`.

Axioms (`axioms.log`): `propext`, `Classical.choice`, `Quot.sound` and the ten `native_decide` certificates of the
theta identities of `lean-pi` (`Pi.cert0G` … `Pi.cert4H`), the same as `TA.C125`. No `sorry`.

What Lean checks is the counting statement for the explicit statistic. That the statistic has no arbitrary choices
(Criterion S of the article) is read on its definitions, not proved in Lean; without it the statement would follow
from `125 ∣ c(n)` alone.

Checks:

- reference: `lake_check.sh` (`lake build Gap`, then `lake env lean Gap/Main.lean`; logs `lake_build.log`,
  `lake_axioms.log`). It is a Lake package (`lakefile.toml`, path requirements `../lean` and `../lean-pi`, same
  `packagesDir` and toolchain). `../scripts/k76/after_row12.sh` runs it once after the long builds of row 12 (it replaced `lake_when_free.sh`, which
  also counted a stopped build and would never have started).
- quick: `check.sh` (about 3 minutes): `stale_check.py` first (every `.olean` of the 114 modules of `../lean` and
  `../lean-pi` in the import closure must be newer than its source, otherwise it stops), then `lean` with `LEAN_PATH` on
  the two build directories; output and exit status in `axioms.log`.
