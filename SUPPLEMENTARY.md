# Supplementary material — artifact

Article: *A crank modulo 125 for the partitions, and its transfer to the Fibonacci–partition gap*

All paths below are relative to the repository root.

## 1. Lean 4 projects

There are four Lake projects, all on `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0`, none with `sorry`:

| Project | Content | Build and axioms |
|---|---|---|
| `lean/` | transfer theorem, Theorems CC and CA, certificates of Part II (automata, products, cells, A6) | `lake build`, then `lake env lean Crank/Axioms.lean` |
| `lean-pi/` | second proof of the analytic step (Theorem Π, Lemma K, Proposition R), combinatorial reduction, Theorem C125 (`TA.C125`), result G | `lake build Pi Pi.C125Axioms`; `Pi/GAxioms.lean` for G |
| `lean-l15/` | result L15 at n = 99 and 124 | section «Lean formalization of result L15» below |
| `lean-gap/` | Corollary 1.2 on the gap (`Gap.gap125`), importing `lean/` and `lean-pi/` | `lake build Gap`, then `lake env lean Gap/Main.lean` (`lake_check.sh`) |

The details of the first project follow; the other three have their own sections below.

- Path: `lean/` (library `Crank`; `lakefile.toml`, `lean-toolchain`).
- Toolchain: `leanprover/lean4:v4.36.0`; Mathlib `v4.36.0` (`[[require]]` in `lakefile.toml`).
- No `sorry` in the project.

Rebuild:

```
cd lean && lake build
lake env lean Crank/Axioms.lean      # prints #check and #print axioms for every main theorem
```

Run `lake exe cache get` in each project before `lake build`. The default target of `lean/` is the library `Crank`; the
certificates A₄ read from the right (`Auto4R`) and A6 (`A6Cert`) are separate targets, and the latter contains the
former (`auto_le6_cert` covers every automaton with at most six states, in both directions). The last build of the default target on the reference machine (10 cores), on 19/12/2026, recompiled every module
that depends on `CrankFast` in 22 658 s of wall-clock time (`lake build Crank`, 18 470 jobs, exit 0, log
`scripts/k76/crank_build.log`): the nine `native_decide` parts `AutoK4P0…8` of `auto4_cert` take
18 400–19 400 s each and run in parallel, `AutoR0…8` 1 800–2 850 s each, `AutoK0…8` 440–1 030 s each. Older reference
logs: `scripts/lean_full_build.log` (12/12/2026) and `lean/prod5_build.log` (13/12/2026).

Main files: `Crank/TR/` (transfer theorem), `Crank/` top level (Theorem CC), `Crank/CA/` (Theorem CA),
`Crank/K125/` (modulus 125: `Eval.lean`, `Auto.lean`, `AutoK*.lean`, `AutoR*.lean`, `Cells.lean`, `Prod5*.lean`,
`ProdAction.lean`, `Weight.lean`, `Theta.lean`), `CrankFast/` (dynamic programme compiled to native code with
`precompileModules`, imported by `AutoKDefs`/`AutoRDefs`). With the 18 `native_decide` parts of `AutoK0..8` and
`AutoR0..8` the full build took 5 614 s on 14/12/2026 (`AutoR0` alone 4 840 s), log `scripts/k33/run_autokr.log`.

## 2. Axioms printed by `#print axioms` (as recorded in the sources)

Recorded in `scripts/k76/axioms_crank_s125.log` (19/12/2026, `lake env lean Crank/Axioms.lean` after
`lake build Crank`, 18 474 jobs, exit 0), except where a row names another log.
"Standard" means exactly `[propext, Classical.choice, Quot.sound]`.

| Theorem | Axioms |
|---|---|
| `Crank.TR.transfer`, `roundtrip`, `converse_good`, `converse_gen`, `valid_all_iff`, `c5_not_all`, `transfer_pow`, `equi_pow`, `transfer_mult` | standard |
| `Crank.cc`, `Crank.TR.cc_from_transfer` | standard + `Crank.atkin_swinnerton_dyer` + `Crank.boxD0…boxD4._native.native_decide.ax_1_1` + `Crank.good_2._native.native_decide.ax_1_1` |
| `Crank.TR.converse_cc` | standard + the same six `native_decide` axioms (no ASD) |
| `Crank.CA.ca7`, `Crank.TR.ca7_from_transfer` | standard + `Crank.CA.andrews_garvan_7` + `cert1_7`, `certC0_7`, `certC1_7`, `certD_7` (`._native.native_decide.ax_1_1`) |
| `Crank.CA.ca11`, `Crank.TR.ca11_from_transfer` | standard + `Crank.CA.andrews_garvan_11` + `cert1_11`, `certC0_11`, `certC1_11`, `certD_11` (native_decide) |
| `Crank.CA.ca7_rank` | standard + `Crank.CA.atkin_swinnerton_dyer_7` + the four `*_7` native_decide axioms |
| `Crank.CA.ca_part1_7` | standard + the four `*_7` native_decide axioms |
| `Crank.CA.ca_part2_11` | standard + the four `*_11` native_decide axioms |
| `Crank.TR.transfer_T`, `equi_parts`, `roundtrip_T` | standard + the eight CA native_decide axioms (`*_7`, `*_11`) |
| `Crank.K125.Prod.check_true`, `prod_cert` | standard + `Crank.K125.Prod.check_true._native.native_decide.ax_1_1` |
| `Crank.K125.Auto.auto_cert` | standard + `Crank.K125.Auto.part0/part1/part2._native.native_decide.ax_1_1` |
| `Crank.K125.AutoK.auto3_cert` | standard + `Crank.K125.AutoK.cpart0…cpart8._native.native_decide.ax_1_1` |
| `Crank.K125.AutoK.auto3R_cert` | standard + `Crank.K125.AutoK.rpart0…rpart8._native.native_decide.ax_1_1` |
| `Crank.K125.AutoK4.auto4_cert` | standard + `Crank.K125.AutoK4.facts` and `Crank.K125.AutoK4.kpart0…kpart8` `._native.native_decide.ax_1_1` |
| `Crank.K125.Cells.no_grouping` | standard |
| `Crank.K125.Cells.forms124` | standard + `Crank.K125.Cells.cert124._native.native_decide.ax_1_1` |
| `Crank.K125.Prod5.prod5_cert_74` / `_99` / `_124` | standard + `Crank.K125.Prod5.check74` / `check99` / `check124` `._native.native_decide.ax_1_1` |
| `Crank.K125.not_free_of_fibre` | standard |
| `Crank.K125.not_free_prod`, `Crank.K125.not_free_prod'` | standard |
| `Crank.K125.Theta.theta_size`, `theta_crank`, `theta_disjoint`, `theta_inj` | standard |
| `Crank.K125.S125.s125_check` (Theorem C125, finite part: 16 pairs, every target `K ≤ 623`, plus a non-vacuity control) | standard + `Crank.K125.S125.s125_check._native.native_decide.ax_1_1` |
| `Crank.K125.S125.a5_ok` (the charge box reproduces `a₅(L)`, `L ≤ 30`) | standard + `Crank.K125.S125.a5_ok._native.native_decide.ax_1_1` |
| `Crank.K125.S125.box_covers` (the box contains every core of size `≤ 3119`) | standard |
| `Crank.K125.LemmaN.lemmaN` (Lemma N for every `k` with `5 ∤ k`: second moment on one-size necklaces is uniform plus `e_{k mod 5}`) | standard |
| `TA.C125` (Theorem C125, project `lean-pi`) | standard + the ten theta certificates `Pi.cert0G…cert4H._native.native_decide.ax_1_1` (`lean-pi/axioms_giro80c.log`) |
| `Gap.gap125`, `Gap.dvd_gap`, `Gap.F_equi` (Corollary 1.2 on the gap, project `lean-gap`) | standard + the same ten theta certificates (`lean-gap/lake_axioms.log`, 19/12/2026) |
| `Gap.E_len` (\|E_n\| + p(n) = F(n+1)) | standard |
| `GT.G_of_cert` (reduction of result G) | standard |
| `GT.G99_final`, `GT.G124_final` (result G at n = 99, 124) | standard + 50 `native_decide` each (`GT.ghead*`, `GT.gpart*_0…48`; `scripts/k88/g_axioms.log`) |

Every `Crank.*` row was re-read on 19/12/2026 from oleans rebuilt that day (the oleans of 14/12 predated a change of
`CrankFast` on 16/12): `lake build Crank` (log `scripts/k76/crank_build.log`, then
`crank_s125_build.log` after adding `S125` and `S125Box` to `Crank.lean`) and `lake env lean Crank/Axioms.lean`
(`scripts/k76/axioms_crank_s125.log`, 0 errors); the result is identical, row by row, to the list recorded
on 14–16/12/2026 (`lean/axioms_14dic.log`, `axioms_14dic_g43.log`, `axioms_15dic_g44.log`,
`s125_build_16dic.log`, `s125box_axioms_16dic.log`, `lemmaN_axioms_16dic.log`). `Crank.lean` now imports `S125`,
`S125Box` and `LemmaN`, so `lake build` builds `s125_check`, `a5_ok`, `box_covers` and `lemmaN`.

## 3. Certificate and verification scripts

Interpreter: `python3` (Python 3 with numpy) on the reference machine; any Python 3 with numpy.
Run from `scripts/`. The expected output is in `<name>_out`; compare its SHA-256 (for `c00` and `c03`
compare the `sha256=` fields, since the files contain timings). Scripts are deterministic (fixed seeds).

### Part I (finite steps of proofs marked **P**; the others are checks)

| Command | Role | SHA-256 of the expected output |
|---|---|---|
| `python3 c01_certificato.py 4` | **P** Theorem CC, part 1 (Computational result, certificate c01) | `ed1ab1cd5102ddeddeae408255e41a83b427e99641410929facf0750acf46c4a` |
| `python3 c02_controllo_modelli.py` | Lemmas P, Q for n ≤ 29; model signatures = real signatures for n ≤ 44 | `e78980813805978e4dba72460612c64a4af6162f268ece2ea94f91ed9615997b` |
| `python3 c00_hash_l56.py 9 14 19 24 29 34` | classes of s on E_n, n ≤ 34 | `3299c28e0e8e6603ef8115556a82f5f9d604f15ae253faa8c4171db3896c2071` |
| `python3 c03_indipendente.py` | independent re-implementation of s (from `c03_DEFINIZIONI.md`) | `864797a647e557038cb6057dc4b9366948842408357e3e5555d25ccfcaec435d` |
| `python3 c04_raggio.py 1 40` | Theorem RF: Li₂ constants, random tables, growth | `ebdabf211f0fe20054fafbaba456e44ce4524cbb62900aab98c6af2696e84440` |
| `python3 c05_raggio.py` | Lemma S_rad, Corollary S_rad, Lemma MR (numerical) | `a40d85ed0cf5e9c93fcda41066e85184b05950ad46a4c42943017ffb2f933942` |
| `python3 a04_certificato_agnostico.py 7` | **P** Theorem CA, t = 7, K ≥ 2 | `1f8e3b835d943023e45b9d67f7ff2a18a58004d3b5a06dbb66b81ef32092d3a0` |
| `python3 a04_certificato_agnostico.py 11` | **P** Theorem CA, t = 11, K ≥ 1 | `6a2f0273235fc79f2a8a9c7ce3111bc4b5fb59c6ee589b07dc4148fed13f27e0` |
| `python3 a05_ca.py 11 19,29` and `python3 a05_ca.py 7 23,31` | s_σ on all words | `c70684ca65cdc75c743718366ae18b35fd956dc14aef66e5b8576e685db91f93` |
| `a06_indipendente/` | independent re-implementation of CA | `USCITA.txt`: `9e7221cc67f5a655559c70827a22cfda62166ad8afe2077e7b87ff3b1c626dd8` |
| `python3 a07_crank_gf.py` | AG crank equidistributed mod 5, 7, 11 up to n = 400 | `505c1ee903ce4edb104b7adcd7b86c075b954da0d374a74519ba31fb9f7ffc7a` |
| `python3 a13_certificato_rfp.py 4 19` | **P** Theorem N, part 1 (79 267 states; output `a12_out/a13_B4_CAP19.txt`) | `ac2635e10b53b13a735608fc236ff802f62b5eda63e437f74e2459d2499dd641` |
| `python3 a12_automa_rfp.py 4 24 24 29` | automaton = definition, n ≤ 24 (`a12_out/B4_n24_29.txt`) | `5c69842abf6d0002a3341f661a87ec944dac7b3345d2a851725e3ad0b8184ada` |
| `python3 a16_gks_passaggi.py 25` | GKS steps (`a12_out/a16.txt`) | `bbd8b30ad345248e6dad536f6f74bc4b36c02c6a6e07427c2e860b6a190f9916` |
| `python3 a14_controlli_rfp.py 124 24` | gks∘Φ = GKS Thm 3; classes on P_n, n ≤ 124 (`a12_out/a14.txt`) | `5feb2187dcac061a0243ff50c8b86978256a1908c52458728e9d2ca46e5da712` |
| `a15_indipendente/` | independent re-implementation of Theorem N | see `ESITO.md` |
| `python3 a08_mod25.py 74` | Lemma O₂₅ counts; classes of σ₂₅ at n = 24, 49, 74 | `1c08b121631eed75713e7d4dc15aa4e150dbfe7c64d5a6f4058c4c00a0aa2fff` |
| `python3 t01_bounds.py` | Lemmas O, G: exact O, H, margins for z ≤ 1400 | output `t01_bounds_out` |
| `python3 t02_progressioni.py` | Proposition P(3): counterexamples, p(n) exact for n ≤ 9000 | output `t02_progressioni_out` |
| `python3 t03_verifica.py` | general construction of the transfer theorem (5, 7, 11, 25, 49, 125) | output `t03_out` |
| `t04_indipendente/verifica.py 1` … `5` | independent re-implementation of the transfer construction | `out_1.txt` … `out_5.txt` |

### Part II (modulus 125)

Command lines with arguments are in the header of each script;
the expected outputs are the `*_out*` files next to each script.

| Result in the article | Scripts | Independent verification |
|---|---|---|
| Proposition B125 (numerical check up to 60 000) | `k01_bersaglio.py` → `k01_bersaglio_out` | — |
| Computational result L (space (a)) | `k02/penum.c` (enumeration of P_124), `k02/k02_mod5.py`, `k02/k03_lift.py` → `k03_out_124` | `k10_indipendente/` (V1–V5, `USCITA.txt`) |
| Computational result L15 (space (a′)) | `k13/p15*.c` (`p15g`, `p15dump`, `p15lift`, `p15stream`, `p15check`, `p15lr`), `k13/check_p15.py` | `k16_indipendente/` (n = 99, `USCITA.txt`) |
| Computational result G (space (b)) | `k02/k04_gks.py`, `k02/k06_hier.py`, `k02/k11b_level125.py` → `k11b_out_124_p0..2` | `k14_indipendente/` (V7) |
| Computational result A5 (space (d)) | `k08/k08_automi.py` (s ≤ 3), `k17/auto.c`, `k17/autopre`, `k17/autorev`, `k17/run_s6.sh`, `k17/run_s6rev.sh` → `k17/s*_totals`, `out6/`, `out6r/` | `k18_indipendente/` (V9, exact, s ≤ 4 and 60 tables s = 5) |
| Computational result Π(3,5) (space (e)) | `k07/k07b_tre_n.py 3 5 0 1`, `k24/prod5_precheck.py` | `k14_indipendente/` (V6) |
| Proposition (formalized) Π(3,5) mod 125 | Lean `Crank/K125/Prod5*.lean`; build log `lean/prod5_build.log` | — |
| Higher powers with Π(3,5) | `k09/k09b_chunk.py`, `k24/prod5_big.py` → `prod5_big_out` | — |
| Theorem W / Computational result W | `k23/weight_fibers.py`, `k23/pa_powers.py`, `k23/weight25.py`, `k23/w2_cores25.py` | `k23_indipendente/` (V12) |
| Proposition H_t checks; 121 remark | `k23/ht_check.py`; `k25/c121_pl.py`, `k25/c121_lift.py` | — |
| Computational result (f), cells; Proposition (formalized) | `k34/forms_law.py` (law of the shape cells), `k02/penum.c` (check at n = 124), `k34/cell_cert.py` → `cell_cert_out`, `k34/cell_cert_core.py` → `cell_cert_core_out`, `k34/cell_cert_b.py`, `k34/cell_cert_planes.py`; table at n = 99: `k34/table_repair.py`, `table_check.py`; Lean `Crank/K125/Cells.lean` | `k34_indipendente/` (V15) |
| Theorem C3 checks | `k20/k20_kappa_r.py`, `k15/k15_nuclei.py`; Lean `Crank/K125/Theta.lean` | `k22_indipendente/` (V11) |
| Computational results L14-lin, L14-quad, L14-d2lin (inductive step, Garvan cells) | `k39.c` (→ `H74.bin`, `k39_out`), `k39_val.py`, `k40_quad.py` → `k40_quad_out`, `k41.c`, `k41_ilp.py` → `k41_k2_out`, `k41_k2_ilp_out`; `k42_depth2.c`, `k42_val.py`, `k43_depth2_dft.c` → `k43_124_log`, `k42_124_out` | — |
| Computational result L14-fun₂ | `k46/k46_full.c` (`./k46_full 74 7100000 m19_74.bin` → `k46_full_74_out`, `m19_74.bin`), `k46/k46_marg.c` (`./k46_marg 124 marg_124.bin`, 2.8·10⁹ partitions, ≈ 30 min), `k46/k46_valida.py` → `k46_valida_out` (against `H74.bin` and `k46_marg`), `k46/k46_percella.py 2 m19_74.bin` → `percella_k2_74_out`, `k46/k46_percella_d2.py marg_124.bin` → `percella_d2_124_out`; cross-checks `k46_ilp.py` → `ilp_k1_74_out`, `ilp_k2_74_out`, `k46_joint.py` → `joint_k2_74_99_out`; positive controls `k46_controllo.py` → `k46_controllo_out` | — |
| Proposition Σ (the quotient does not see c₁) | `k47/r_formula.py` → `r_formula_out` (formula for r), `k47/h0.py` → `h0_out` (c₃ = 0 on cores), `k47/s_zero.py` → `s_zero_out`, `k47/identita_beta.py` → `identita_beta_out` (case 5 ∤ w), `k47/caso0_R25.py 700` → `caso0_R25_out` (table F), `k47/caso0_griglia.py` → `caso0_griglia_out` (case 5 ∣ w, 48 828 125 classes of α mod 125, ≈ 20 s with numpy); checks `k47/nuclei_legge.py 1000` → `nuclei_legge_out_1000`, `k47/beta_celle.py 1000` → `beta_celle_out`, `k47/c3_dipendenza.py 24 29 49` → `c3_dipendenza_out`, `k46/k47_quoz_m0 n cap` → `k47_quoz_74_out`, `k47_quoz_99_out` | `k48_indipendente/` (`USCITA.txt`: n = 24, 49, 74, 99, with negative controls) |
| Certificate L14-gks₂ (n = 74, 99, 124) | `cc -O2 -o k49/k49_gks2b k49/k49_gks2.c`; `k49/k49_gks2b n` → `k49/k49_<n>_out`, `k49/pair_<n>.bin`; validation `k49/k49_val.py`; `k49/k49_pairs.py k49/pair_124.bin` → `k49_pairs_124_out` (≈ 30 min) | — |
| Proposition Σ₇, dihedral rigidity of the core cycles | `uv run --with sympy --with numpy python k50/isom.py` → `k50/isom_out`; `k50/sigma7.py` → `k50/sigma7_out` (needs PARI/GP `gp` for `qfauto`) | — |
| Propositions B and A₀-aff | `uv run --with sympy --with numpy python k51/pair_isom.py r` (r = 2, 3, 4) → `pair_isom_<r>_out`, `pair_isom_good_<r>.npy`; `k51/pair_verify.py r 60`; `k51/bcrank.py 2 3 4 …`; `k51/e2e.py 74` → `e2e_74_out` (≈ 3 min); `k51/a0_isom.py r 1000 3000000` (r = 0..3) and `k51/a0_isom_mix.py 0 2000 5000000` (needs PARI/GP, ≈ 10 min each) | `k52_indipendente/` (V17: AB, D_t) |
| Proposition AB (the Garvan cell splits in two) | `k51/scomp.py 380` (exact counts), `k51/scomp_big.py 1200` → `scomp_big_out`, `k51/check_p.py 6004` → `check_p_out`, `k51/check_cells.py` → `check_cells_out`, `k51/watson.py 120` → `watson_out`; pieces: `k51/bfixed.py`, `k51/bfixed_pieces.py`, `k51/bfixed_res.py`, `k51/a0_res.py` (each → `*_out`) | — |

### Part II command lines

Paths are relative to `scripts/`; each command runs **in the directory of the script** (several scripts
import siblings, read `cache/` or `exec` a sibling file). `PY` is `python3`. Sources of the
arguments: `sys.argv` parsing, the `.sh` runners and the headers of the `*_out*` files.
Marked **[verified]**: rerun on 14/12/2026 in under 10 s, output identical to the stored file (timings aside).
Marked **[inferred]**: deduced from the layout of the stored output, not written in any runner.

**C binaries.** No compile line is recorded anywhere in the repository for `k02/penum.c`, `k13/p15*.c`,
`k13/relcheck.c`, `k17/auto.c`: (compile line not recorded). The compiled binaries are not included; `cc -O2 -pthread` builds the sources. In `k17/`, `auto`, `autorev`, `autopre` are three successive builds of `auto.c` (file times
19:42, 20:13, 20:33 on 12/12); the current `auto.c` has the time of `autopre`.

**k01 — Proposition B125** (in `scripts/`)
```
PY k01_bersaglio.py 60000 > k01_bersaglio_out        # 60000 is also the default
```

**k02 — results L and G** (in `k02/`; `penum` must be built in `k02/`, `kdrv.py` calls it and caches laws in `cache/`)
```
PY k02_mod5.py 124 1,2,3,4,5,6,7,8,9,20               # stage 1, stdout only (no stored file)
PY k03_lift.py 124 1,2,3,4,5,6,7,8,9,20 > k03_out_124  # stages 1+2
```
The statistic list (crank, ℓ, λ₁, durfee, ω, distinct, BG, odd, nlam, sumsq = indices 1–9, 20 of `penum.c`) is
confirmed by the cache key `cache/h124_e77cbb18cbb7704c.npy` = sha1 of `124|[(1,5),…,(20,5)]|None`.
`k04_gks.py` is a library (class `Exact`, no command line); it is used by `k06_hier.py` and `k11b_level125.py`.
```
K06_STOP=25 PY k06_hier.py 124 > k06_out_124           # [inferred] K06_STOP=25: the file has no "level 25" line
for p in 0 1 2; do PY k11b_level125.py 124 $p 3 > k11b_out_124_p$p; done   # [inferred] from "n=124 part p/3"; needs cache/k06_124_25.pkl
sh run_G99.sh                                          # n = 99: k06_hier.py 99 > k06_out_99; k11b_level125.py 99 p 3 > k11b_out_99_p{0,1,2}
```

**k13 — result L15** (in `k13/`; dumps in `dati.noindex/`, symlinked as `d<n>core.bin`)
```
./p15dump 99 core d99core.bin                          # usage: p15dump n kind out.bin
./p15dump 124 core d124core.bin                        # dump124.log: "n=124 kind=core: 2841940500 partitions written"
sh run99core_0.sh; sh run99core_1.sh                   # n = 99, level 5: ./p15g 99 1073740501 884713899 5 0,…,0 c0,c1,c2 z99core/c<c>.txt core 0,1,…,14
sh pipe_lr.sh 99 8                                     # n = 99, levels 25 and 125 (log: pipe99_lr.log); [inferred] K = 8: 175 lines in 22 job files
sh pipeline124.sh                                      # n = 124, level 5: ./p15stream d124core.bin 5 0,…,0 0 1 2 chunks5.txt 8 z124core/lev5.txt, then lines_of.py + p15check
sh pipe124_lr.sh                                       # n = 124: runs pipe_lr.sh 124 8; second worker: sh lr124_rev.sh
./relcheck d99core.bin; ./relcheck d124core.bin        # the two relations mod 5; output redirection to z*core/relcheck.txt (arguments not recorded)
```
Also recorded: `run99_0.sh`, `run99_1.sh` (`./p15 …`, quotient-size space, output `z99/`), and the superseded
level-25 route `lift99_0.sh`, `lift99_1.sh` → `pipeline99.sh` (`p15lift`, output `l99core*/`, `z99core/cand*`).
The step `z99core/c*.txt → lines5.txt → lines5_exact.txt` at n = 99: (arguments not recorded; the n = 124 analogue
is `PY lines_of.py <zeros> > lines5.txt; ./p15check <dump> 5 lines5.txt > lines5_exact.txt` in `pipe124_lr.sh`).
`check_p15.py` (usage `PY check_p15.py n c0,c1,c2 zeros.txt [lq|core]`, n = 24 per the notes): the zeros file and
the kind used are (arguments not recorded); output to stdout, no stored file.

**k08 — A5, s ≤ 3** (in `k08/`)
```
PY k08_automi.py                                        # no arguments: sanity check at n = 24 only (stdout)
PY k08_search.py 124 2 > k08_out_124_s2                 # [inferred] from the "totals (weight vectors…)" line
for p in 0 1 2 3 4 5; do PY k08_search3.py 124 3 $p 6 > k08_out_124_s3_p$p; done          # [inferred] 6 files × 36 tables
for p in 0 1 2; do K08_REV=1 PY k08_search3.py 124 3 $p 3 > k08_out_124_rev_s3_p$p; done  # [inferred] 3 × 72 tables
sh rev3_resume.sh                                       # completes rev s = 3: K08_REV=1 PY k08_resume.py 124 3 p 3 k08_out_124_rev_s3_p<p>
sh run_extra.sh                                         # n = 124, 249, 374, s = 1, 2: k08_out_<n>_fw_s<s>, k08_out_<n>_rev_s<s>
```

**k17 — A5, s ≤ 6** (in `k17/`; modes `auto search n s part parts`, `auto check n s`, `auto count`; env `K17_REV`, `K17_PRE`)
```
for p in 0 … 9; do ./auto search 124 5 $p 10 > out/s5_p$p 2> out/s5_p$p.log; done   # [inferred] file names; s5_totals = the "totals" lines of out/s5_p0..9 (checked)
sh run_s6.sh                                            # K17_PRE=1 ./autopre search 124 6 p 200 > out6/p<p>; s6_totals = "totals" lines of out6/p0..199 (checked) + summary line
sh run_s6rev.sh                                         # K17_PRE=1 K17_REV=1 ./autopre search 124 5 p 10 > out5r/p<p> (s5_rev_totals, checked), then s = 6 → out6r/
```
`s1234_totals`, `s34_totals` (`./auto search N s 0 1`, N = 124, 249, 374, s = 1..4) and `s1234_rev_totals`,
`s1234_rev_249_374_totals` (reverse reading): the parameters are in each "totals" line, the binary and the
environment are (arguments not recorded). `check_out`, `check_pre_out`, `check_rev_out` (`auto check n s`) and
`brute_check.py` (optional seed, default 1): (arguments not recorded) beyond the n, s printed in the files.

**k07, k24, k09 — Π(3,5) and higher powers**
```
cd k07; PY k07b_tre_n.py 3 5 0 1 > k07b_out_J3_E5                      # J=3, |e|<=5, part 0 of 1 (header line)
cd k07; K07_PRIME=1 PY k07b_tre_n.py 3 5 0 1 > k07b_out_J3_E5_P2        # second prime P' = 2147479751 = primes(2)[1]
cd k24; PY prod5_precheck.py > prod5_precheck_out                       # default N = 74, 99, 124
cd k09; for a in "11 2 116" "5 4 599" "11 3 721"; do PY k09b_chunk.py $a 3 5; done >> k09b_out_J3_E5   # args t a N J Emax, from the headers; redirection [inferred]
cd k24; sh run_big.sh                                                   # PY prod5_big.py t N for (5,599) (11,721) (7,2301) (5,2474) > prod5_big_out
```

**k23, k25 — Theorem W, Proposition H_t, modulus 121**
```
cd k23; PY weight_fibers.py > weight_fibers_out                         # no arguments [verified]
cd k23; PY pa_powers.py                                                 # no arguments, stdout only (no stored file)
cd k23; PY weight25.py > weight25_out                                   # no arguments [verified]
cd k23; PY w2_cores25.py > w2_cores25_out                               # no arguments [verified]
cd k23; PY ht_check.py > ht_check_out                                   # no arguments (first lines verified)
cd k25; PY c121_pl.py 11 116 -1 0 1 2 3 4 5 6 7 8 9 10 > c121_pl_out_116  # [inferred] piece -1 then 0..10 in the file
cd k25; PY c121_lift.py 11 116 > c121_lift_out_116                      # from the header line
cd k25; PY c121_lift.py 5 24,49,74,99,124,249 > c121_lift_gks_5         # [verified]
cd k25; PY c121_lift.py 5 124,249,374 "(1,1,0,0,0)" > c121_lift_control_5   # base line (1,1,0,0,0) per the notes [verified]
```

**k20, k15 — Theorem C3 checks**
```
cd k20; PY k20_kappa_r.py 24 > k20_out                                  # [verified]
cd k15; PY k15_nuclei.py > k15_nuclei_out                               # no arguments [verified]
```

## 4. Independent verifications

Every directory `*_indipendente/` contains an implementation written by a separate model instance that had read only the
corresponding `*_DEFINIZIONI*.md` file, not the project code, and its output (`USCITA.txt` or `ESITO.md`).

## 5. English index of the script names

The scripts keep their original (Italian) names, which the article cites; this index gives their meaning.

| Name or fragment | Meaning | Used for |
|---|---|---|
| `certificato` (`a04_certificato_agnostico.py`, `a13_certificato_rfp.py`, `c01_certificato.py`) | certificate | finite steps of proofs (Theorems CA, N, CC) |
| `agnostico` | agnostic (any statistic) | `a04`: cells valid for every statistic, T = 7, 11 |
| `indipendente/` (`a06_`, `a09_`, `a15_`, `t04_`, `k10_`…`k28_`) | independent verification | code written from the definitions only |
| `automa_rfp` (`a12_automa_rfp.py`) | automaton of the regular statistic | Theorem N, regularity |
| `raggio` (`c04_raggio.py`, `c05_raggio.py`) | radius | Theorem RF |
| `grandiK` (`a10_grandiK.py`) | large k | Theorem CA, checks at large k |
| `bounds`, `progressioni`, `verifica` (`t01`, `t02`, `t03`) | bounds, progressions, check | transfer theorem, Lemmas G and F, progressions of the excess |
| `bersaglio` (`k01_bersaglio.py`) | target | Proposition B125 |
| `uscita`, `USCITA.txt`, `_out` | output | recorded outputs |
| `pezzi`, `tratti` (`t7_pieces356.py`) | pieces | Proposition T₇ |

## The isometry g of Proposition B (16/12/2026)

For each class M ≡ 2, 3, 4 (mod 5), on the charges x = (c₁,…,c₄, d₁,…,d₄) of a pair of 5-cores (c₀, d₀ = −sum),
g(x) = (A′x + b′)/5 with the integer matrices below (rows = output coordinates), and f the function of Remark
`rem:C125rule`. Exact checks (`scripts/k72_verifica/rc001/g_esplicita.py`, output `g_esplicita_out`): the
total size |κ| + |κ′| is invariant as a polynomial; g(x) is integral for every x of the class (checked on all residues
modulo 5, which suffices since A′ and b′ are integral); g⁵ = id as a polynomial map; f∘g − f ≡ 1 on the class (for
M ≡ 3, f∘g − f ≡ 2 and g³ is used).

- M ≡ 2: A′ = [[0,0,0,0,0,0,−5,0],[−1,−2,2,1,−1,3,2,1],[−2,1,−1,2,−2,−4,−1,−3],[2,−1,1,−2,2,−1,1,−2],[−2,1,−1,−3,−2,1,−1,−3],[−3,−1,1,−2,2,−1,1,3],[1,−3,−2,−1,−4,−3,−2,−1],[5,5,5,5,0,0,0,0]], b′ = [0,2,−1,−4,−1,1,−2,0].
- M ≡ 3: A′ = [[−1,3,2,1,−1,−2,2,1],[3,1,4,2,3,1,−1,2],[−3,−1,−4,−2,2,4,1,3],[1,−3,−2,−1,−4,−3,−2,−1],[−1,−2,2,1,−1,3,2,1],[3,1,−1,2,3,1,4,2],[2,4,1,3,−3,−1,−4,−2],[−4,−3,−2,−1,1,−3,−2,−1]], b′ = [3,1,−1,−3,3,1,−1,−3].
- M ≡ 4: A′ = [[−3,−1,1,−2,2,4,1,3],[2,−1,1,3,2,−1,1,3],[−3,−1,−4,−2,2,−1,1,−2],[2,−1,1,−2,−3,−1,1,−2],[−1,−2,−3,−4,−1,−2,−3,1],[−1,−2,2,1,−1,−2,−3,−4],[4,3,2,1,4,3,2,1],[−1,−2,−3,1,−1,3,2,1]], b′ = [2,2,−3,−3,−1,−1,−1,−1].

## Verification of Theorem C125 (16/12/2026)

`scripts/k72_verifica/`: `regola/` (blind re-implementation and counts at 74, 99, 199), `confronto/`
(partition-by-partition comparison: 0 differences on 7 089 500 + 10⁶ + 10⁶ partitions), `riduzione/` (Proposition D,
A₀ ⊔ B, freeness, Proposition B on actual elements, K = 2, 3, 4), `modulare/` (the modular step, sources in `FONTI.md`,
PARI/GP membership tests), `sigma125/` (the finite check modulo 125 behind Φ on 5 | w), `LEAN.md` (build and axioms),
`referee/` (new adversarial review and the answers).

## The closed form and the dissection of the cores (17/12/2026)
`scripts/k78/` (`rr_identity.py N α j`: the closed form V/E = E(q⁵)⁵(W₀G(q⁵) + W₁qH(q⁵)), exact in ℤ[ω], all 16
pairs up to q⁶⁵⁰, `rr_650.txt`) and `scripts/k79/` (`README.md`): `chain.py` (Lemma `lem:Bdiss` up to q¹⁰⁰⁰
and the constants W₀, W₁), `adiss.py` and `acrank.py` (Conjecture `conj:Adiss` up to x²⁰⁰, two equivalent forms),
`nrv2.py` (the three values of the core series per residue), `kform.py` (the dissection of 1/((ζx;x)(ζ⁻¹x;x)) up to x⁴⁰⁰
and W₀ = K, W₁ = (ζ+ζ⁻¹)K), negative controls `eis.py`, `adouble.py`, `tgen.py` (t = 7). The diagonal form 8(|κ|+1) = U²+5v²+A²+B² and the four theta products: `four.py` (`four_60_out.txt`), `four2.py`,
`diag.py`, `diag2.py`, `cosets.py`, `split.py`, `zeros.py`, `tz.py`. Independent verification V27:
`scripts/k80_indipendente/` (`verify.py`, `USCITA.txt`, written without access to k78/k79; all six claims PASS).

## Lean formalization of result L15 (n = 99 and n = 124)
Separate Lean project `lean-l15/` (same toolchain and Mathlib as `lean/`). **Proved, no `sorry`:**
`L15.L15_of_certs` (`L15/Final.lean`): for every n, six Boolean checks (relations mod 5, level-5 DFTs, cover of the
level-5 zeros by lines, validity of the line data, level-25 DFT of each line, exact counts mod 25 of the listed
level-25 zeros) imply that no `a·S + k` (a ∈ ℤ^15, k ∈ ℤ) is equidistributed modulo 125 on the partitions of n.
`#print axioms` (`L15/Axioms.lean`, log `scripts/k77/axioms_l15_of_certs.log`, sum_g_5, sum_g_25, wp25_spec): `propext`, `Classical.choice`, `Quot.sound` and three small `native_decide`
(sums of 25–125 powers of g in F_P). The statistics are those defined in `L15Fast/Stats.lean`: equal to the C dump by a
hash mod 125 on all partitions of 24 and 74, and ℓ(κ) and the charges agree with the 5-core computed by removing rim
hooks on all 9 295 partitions of n ≤ 25 (verified numerically, not proved). **n = 99 is checked by Lean:**
`L15.L15_99_final` (`L15/FinalN99.lean`, no hypotheses): no `a·S + k` is equidistributed modulo 125 on the partitions
of 99; `#print axioms` (`L15/AxiomsFinal99.lean`, log `scripts/k77/axioms_final99.log`): the three
standard axioms and 57 `native_decide` (the 50 level-25 groups `c25N99G*`, `cert`, `cov`, `lines`, `rel`, two sums of
powers of g and `wp25_spec`), so the trust base includes the Lean compiler and the precompiled `L15Fast` code.
**n = 124:** level 5 compiled (`Cert5N124`); the 44 level-25 groups are compiled two at a time with the checker
`cert25cntH` (≈ 6.3 GB of RAM each, ≈ 6 500 s per group; group G0 with `cert25cntG`); all 44 passed (log `scripts/k77/c25_124_done.log`). `L15.L15_124_final`: the three standard axioms and 51 `native_decide` (log `scripts/k77/axioms_final124.log`).

## Lean formalization of result A5 for every s ≤ 6, both directions (A6)
Project `lean/`, files `Crank/K125/A6Red.lean`, `A6Ord.lean`, `A6OrdR.lean`, `A6Count.lean`,
`A6Cert.lean`, the parts `A6F/`, `A6P/` and the precompiled checker library `CrankSix` (`A6Run`). **Proved, no
`sorry`:** `Crank.K125.A6Red.auto6_of_check`: if `facts6 c` and `A6Run.checkCode6 c` hold for every code
c < 6^12 of a transition table with 6 states, then no additive automaton with 6 states on the letters 1, 2 (weights in
ℤ/5, any final weights) has a statistic equidistributed modulo 5 on E_124, read from the left or from the right. The
reductions are those of 4 states (unreachable rows, breadth-first renaming, coboundaries along the BFS tree, scaling)
plus a translation by the letter values, which makes the weight vanish at one more edge and shifts the statistic by a
constant. `auto_le6_cert` extends the statement to every s ≤ 6 (smaller tables embed in 6 states), so it contains
`auto4_cert` and `auto3R_cert`. **Computation:** 250 `native_decide` parts (`A6F.f000…f049` for `facts6`,
`A6P.p000…p199` for `checkCode6`) (log `a6_done.log`, one line
per part with exit code and seconds); all 250 passed.
`lake build Crank.K125.A6Cert` and `lake env lean Crank/K125/AxiomsA6.lean` give the three standard axioms and 251 `native_decide`, the 250 parts and the count `A6Count.osIter_124` (log `scripts/k76/axioms_a6.log`).

## Lean formalization of result G (17/12/2026)
Project `lean-pi/`, files `Pi/GLaw.lean`, `Pi/GPart.lean`, `Pi/GSpec.lean`, `Pi/GCanon.lean`,
`Pi/GCert.lean` (no `sorry`) and the computable checker `GFast/Defs.lean` (core Lean only, precompiled library
`GFast`). **Proved with the three standard axioms only:** `GT.G_of_cert`: if `head n P₁ g₁ = (N, true)`, N ≤ K·S and the
K Boolean parts `part n P₁ g₁ P₂ g₂ S k` pass, then for every v = (a, b) ∈ (ℤ/125)⁹ and every shift k the statistic
a·c(λ) + b·|Q(λ)| + k is not equidistributed modulo 125 on the partitions of n ≤ 124 (Mathlib's Young diagrams, the
5-core charges `Phi` and the 5-quotient `quot` of the C125 formalization). The chain: the law of the statistic by
Littlewood's decomposition, T(v) = Σ_w A_w(v)·B_w(v) in F_P (`GT.law`, `sum_eq_Tsp`); equidistribution forces
T(e·v) = 0 for every e ≢ 0 when g has order 125 (`Tsp_zero_of_equi`); T is invariant under permutations of b
(`Tsp_perm`); p(k) for k ≤ 24 from E·E⁻¹ = 1 (`card_partition`); every entry of the fast tables is T(u + 25t) in F_P
(`entry_eq`: the cores in the box [−9, 9]⁴ are all the cores of size ≤ 124, truncated convolutions are the sums over
compositions); the reduction to canonical vectors (units × S₅: first coordinate ≢ 0 mod 5 equal to 1, b sorted by the
base-5 digits read from the lowest, `GT.reduce`); the three levels T(25x), T(5z), T(v) with the canonical lifts only
(`canon_contra`). The primes P₁ = 268430251, P₂ = 268429751 (≡ 1 mod 125, < 2²⁸, primality by `norm_num`) and the
order of g₁ = 156922081, g₂ = 261173060 are decided by the kernel. The computation: `GT.ghead99`, `GT.ghead124`
(723 canonical level-1 zeros, T(0) ≠ 0) and 49 parts of 15 level-1 zeros per n (`Pi/GC/`, one `native_decide` each),
assembled in `GT.G99_final`, `GT.G124_final` (`Pi/GFinal99.lean`, `Pi/GFinal124.lean`); axioms in
`scripts/k88/g_axioms.log`. The prototype `scripts/k88/gproto.py` gives the same counts
(760 and 1 165 cores, 723 canonical level-1 zeros at both n; the 87 700 level-1 zeros counted as tuples are the
2 860 multisets of the article). Commands: `lake build GFast Pi.GFinal99 Pi.GFinal124` and
`lake env lean Pi/GAxioms.lean`. **Completed 17/12/2026,
15:26**: 100 parts out of 100 with exit 0 (`k88/g_done.log`; the two parts 0, which hold almost all the level-2 zeros,
took 7 874 s and 10 081 s), `lake build Pi.GFinal99 Pi.GFinal124` successful (18 573 jobs, `k88/gfinal_build.log`);
axioms of `GT.G99_final` and `GT.G124_final`: standard plus 50 `native_decide` each (`ghead` and 49 parts,
`k88/g_axioms.log`).

## Lean formalization of Theorem Π, lattice part, and of the bijection c ↦ (U, v, A, B) (17/12/2026)
Separate Lean project `lean-pi/` (same toolchain and Mathlib as `lean/`; `README.md` with the commands).
**Proved, no `sorry`:**
- `Pi.theta_delta_zero` (`Pi/Reduce.lean`): if a certificate passes the Boolean check `certOK`, then
  Σ_{Q(y)=N} δ(y) = 0 for every N, with Q = y₁² + y₂² + y₃² + 5y₄² and δ = φ_L − ε φ_R. Axioms: the three standard ones.
- `Pi.cores_eq_theta` (`Pi/Delta.lean`): the signed count of the n-vectors of 5-cores with 8(|κ|+1) = N and
  Σ i cᵢ ≡ r (mod 5), by Q(c) mod 5, equals the N-th theta coefficient of φ_L. Axioms: the three standard ones.
- `Pi.pi_all` (`Pi/Main.lean`) and `Pi.pi_cores` (`Pi/Final.lean`): the eight identities, on the lattice and on the
  5-cores, for every N. Axioms: the three standard ones and 8 `native_decide` (`Pi.cert{0..3}{H,G}`), run on the
  precompiled `PiFast` code (`lean-pi/axioms_giro73.log`, exit 0).

The check `certOK` compares Σ_{g∈G} δ(gy) with Σ_{g∈G} R(gy) on about 5·10⁵ points (R is the combination of the relations of
`k81/cert_*.json`, translated by `lean-pi/gen_data.py`). Negative controls on the same compiled code
(`lean-pi/bench_neg_out.txt`): one coefficient changed, one relation removed, the empty certificate and the wrong sign
all give `false`.
- `Pi.cores_conj` (`Pi/Conj.lean`): conjugation cᵢ ↦ −c_{4−i} keeps the size and the class and sends Q(c) to
  8Σ i cᵢ − Q(c), so N_{r,v} = N_{r,3r−v}. Axioms: the three standard ones.
- `Pi.lemmaA0` … `Pi.lemmaA3` (`Pi/LemmaA.lean`): Proposition `prop:conjred` in theta form, composed with Δ and Π. In every
  commutative ring with ζ⁵ = 1 and 1 + ζ + … + ζ⁴ = 0, for every N, Σ ζ^{Q(c)} over the 5-cores of the size and of the class
  r ≤ 3 is ζ^{v₀}(X + (ζ + ζ⁴)Y), where X, Y are integer combinations of the theta coefficients of φ_R. Axioms: the three
  standard ones and 2 `native_decide` each (the two certificates of that r).

- `Triple.cauchy`, `Triple.finite_jtp`, `Triple.jtp_coeff` (`Pi/Triple.lean`): Cauchy's q-binomial theorem, the finite
  triple product at q = x^c, z = x^a, and the Jacobi triple product coefficient by coefficient: for a, b ≥ 1, a + b = c and
  n ≥ 2N, the coefficient of x^N in ∏_{k<n}(1 − x^{a+ck})(1 − x^{b+ck})(1 − x^{c(k+1)}) is Σ(−1)^j over the integers j with
  aj + c·j(j−1)/2 = N. Own proof, no external formalization. Axioms: the three standard ones.
- `Pi.theta_prod`, `Pi.theta_phiR_prod` (`Pi/ThetaProd.lean`): the theta coefficients of a product weight are the
  coefficients of a product of four series, and those of φ_R are the coefficients of a product of four truncated Jacobi
  products X^{k a₀²}·P(X^{40k}) (k = 1, 1, 1, 5). Axioms: the three standard ones.
- `Pi.cores_eq_prod` and `Pi.cores_eq_prod_{0..3}{H,G}` (`Pi/CoresProd.lean`): the signed counts of 5-cores of the eight
  identities are ε times these coefficients. Axioms: the three standard ones and the `native_decide` of the certificate
  (`lean-pi/axioms_giro74.log`).

- `Triple.finite_jtp_z`, `Triple.jtpz_coeff` (`Pi/TripleZ.lean`): the same with z a unit of the coefficient ring (z w = 1,
  e.g. z = ζ²): for n ≥ 2N + 2 the coefficient of x^N in ∏_{k<n}(1 − z x^{ck})(1 − w x^{c(k+1)})(1 − x^{c(k+1)}) is Σ(−1)^j z^j
  over the integers j with c·j(j−1)/2 = N. Axioms: the three standard ones. Neither statement is the two-variable identity
  in ℤ[z, z⁻¹][[q]].
- `Triple.dissect_theta` (`Pi/Dissect.lean`): Σ_j (−1)^j ζ^{2j} x^{j(j−1)/2} = (1 − ζ²) f(−x¹⁰, −x¹⁵) + (ζ⁴ − ζ³) x f(−x⁵, −x²⁰),
  coefficient by coefficient; in every commutative ring for the weight (−1)^j ζ^{(2j mod 5)}, which is (−1)^j ζ^{2j} when ζ⁵ = 1.
  Axioms: the three standard ones.
- `Triple.dissect_prod` (`Pi/DissectProd.lean`): for ζ⁵ = 1, 1 ≤ N and n ≥ 2N + 2, the coefficient of x^N in
  ∏_{k<n}(1 − ζ²x^k)(1 − ζ³x^{k+1})(1 − x^{k+1}) (the truncation of (1 − ζ²)(x;x)(ζ²x;x)(ζ⁻²x;x)) is
  (1 − ζ²)[x^N]P25(10, n) + (ζ⁴ − ζ³)[x^{N−1}]P25(5, n), with P25(a, n) the truncation of f(−x^a, −x^{25−a}).
  Axioms: the three standard ones.
- `Triple.dissect_Q3` (`Pi/DissectProd.lean`): in a domain with ζ⁵ = 1, ζ ≠ 1, the truncation of (x;x)(ζ²x;x)(ζ⁻²x;x) has
  [x^N] = [x^N]P25(10, n) + (ζ + ζ⁴)[x^{N−1}]P25(5, n), i.e. (x;x)(ζ²x;x)(ζ⁻²x;x) = f(−x¹⁰, −x¹⁵) + (ζ + ζ⁻¹) x f(−x⁵, −x²⁰)
  coefficient by coefficient. Axioms: the three standard ones.
- `Triple.dissect_Q3_ring` (`Pi/DissectBase.lean`): the same in every commutative ring with 1 + ζ + … + ζ⁴ = 0, by change of
  base from the domain ℤ[t]/Φ₅. Axioms: the three standard ones.
- `Triple.Q3_mul_D2` (`Pi/DissectBase.lean`): the truncation of (x;x)(ζ²x;x)(ζ⁻²x;x)·(ζx;x)(ζ⁻¹x;x) is the truncation of
  (x⁵;x⁵), in the same rings. Axioms: the three standard ones.
- `Triple.dissect_series`, `Triple.Q3s_mul_D2s`, `Triple.Q3s_eq_div` (`Pi/DissectSeries.lean`): the same identities in R⟦X⟧,
  for the limits of the truncated products (`lim`, `lim_mul`): (x;x)(ζ²x;x)(ζ⁻²x;x) = f(−x¹⁰, −x¹⁵) + (ζ + ζ⁻¹) x f(−x⁵, −x²⁰)
  = (x⁵;x⁵)/((ζx;x)(ζ⁻¹x;x)). Axioms: the three standard ones.
- `Triple.inv_D2s_eq` (`Pi/DissectGH.lean`): 1/((ζx;x)(ζ⁻¹x;x)) = G(x⁵) + (ζ + ζ⁻¹) x H(x⁵) in R⟦X⟧, the dissection of
  Proposition `prop:closed`, with G, H defined as inverses of limits of truncated products. Axioms: the three standard ones.
- `Pi.P5s_mul_G`, `Pi.P5s_mul_H`, `Pi.theta_phiR_series` (`Pi/ThetaSeries.lean`): f(−x, −x⁴) = E(x⁵)/G(x) and
  f(−x², −x³) = E(x⁵)/H(x) in ℤ⟦X⟧, and θ_N(φ_R) as the coefficient of a product of four formal power series (the limits of
  the factors J). `Pi.PHs_eq`, `Pi.PGs_eq`: P_H = E(x⁵)³E(x²⁵)/(G^r H^{3−r} H(x⁵)) and the same for P_G/x, as identities in
  ℤ⟦X⟧. Axioms: the three standard ones.
- `Pi.cores_series_0H` (`Pi/CoresSeries.lean`): for the identity (0, H) the signed counts of 5-cores are ε times the
  coefficients of X⁸·P_H(X⁴⁰), with P_H the series of `PHs_eq`; `Pi.cores_series_3G` the same for (3, G) with X³²·P_G(X⁴⁰).
  `Pi.cores_series` (eight instances `cores_series_rX'`): for all eight identities the signed counts are ε·[X^N] X^s·F(X⁴⁰),
  F a product of four factors f(−x^a, −x^{5−a}), f(−x^{5a}, −x^{25−5a}), each identified with E(x⁵)/G(x), E(x⁵)/H(x),
  E(x²⁵)/G(x⁵) or E(x²⁵)/H(x⁵); `Pi.cores_series_PHG` (eight instances): the form of the article, X^{8(r+1)}P_H(X⁴⁰) for H
  and X^{8(r+1)+40}(P_G/x)(X⁴⁰) for G. Axioms: the standard ones and the `native_decide` of the certificate.
- `Pi.J31`, `Pi.J11`, `Pi.J15`, `Pi.J35` (`Pi/CoresProd.lean`): the four factors with explicit shifts and scale x = X^40.

- `Pi.E1s_eq`, `Pi.step1` (`Pi/Step1.lean`, round 75): (x;x)_∞ = G⁻¹H⁻¹(x⁵;x⁵)_∞ in ℤ⟦X⟧, and Step 1 of Theorem
  `conj:Adiss`, P_H + (ζ + ζ⁴)·x·(P_G/x) = E(x⁵)³G^{1−r}H^{r−2}F(ζ, x) in R⟦X⟧ for every commutative ring with
  1 + ζ + … + ζ⁴ = 0 and r ≤ 3. Axioms: the three standard ones.
- `Pi.adiss` (`Pi/Adiss.lean`, round 75): Theorem `conj:Adiss` for r = 0…3 with its constants c_{α,r}, in the variables
  of the n-vectors: for ζ⁵ = 1, 1 + ζ + … + ζ⁴ = 0 and every N, Σ ζ^{Q(c)} over the vectors with 8(|κ|+1) = N and
  Σ i cᵢ ≡ r is c_{α,r}·[X^N] X^{8(r+1)}·E(x⁵)³G^{1−r}H^{r−2}F(ζ, x) at x = X⁴⁰. Axioms: standard and the eight
  `native_decide` of the certificates (`lean-pi/axioms_giro75.log`). The statement is checked from the Lean definitions
  in exact arithmetic (`scripts/k83/adiss_check.py`: 656 coefficients, 0 mismatches; wrong constants: 328 mismatches).

- `Pi.lemmaA4` (`Pi/Zero.lean`, round 75): the component A₄ = 0 on the n-vectors (GKS 1990, Thm. 2): Σ ζ^{Q(c)} = 0 over the
  vectors with Σ i cᵢ ≡ 4, from two certificates θ_N(φ_L) = 0 (`cert4H`, 0 relations; `cert4G`, 88 relations; generated by
  `k81/fine.py … zero`, re-checked by `k81/check_cert.py`) and the conjugation. Axioms: standard and two `native_decide`.

- `Kron.D_eq` (`Pi/Kron2D.lean`, round 76): Kronecker's identity f(x)f(y)K(x,y) = J·f(xy) in two formal variables,
  coefficient by coefficient, from the two functional equations; `Jac.Es_cube` (`Pi/Jacobi.lean`): (q;q)³ =
  Σ (s+1)(−1)^s q^{s(s+1)/2}; `Kron.spec` (`Pi/KronSpec.lean`): the specialization x = q^{5b}, y = q^{5a}, Q = q^{25};
  `Kron.lemmaK_T1`, `lemmaK_T2` (`Pi/LemmaK.lean`): T₁·H(q⁵) = E(q²⁵)²(qG² + q²GH + q³H²), T₂·G(q⁵) =
  E(q²⁵)²(q²G² − q³GH + q⁴H²), with T_a = Σ_b (S(a,b) − S(5−a,5−b)). Axioms: standard.

- `Pi.lemmaK_dissect`, `Pi.propR`, `Pi.propR_closed`, `Pi.propR_vanish` (`Pi/PropR.lean`, round 77): Lemma `lem:Bdiss` in
  the form T_a = Σ_{s=1}^4 q^s·b_{a,s}(q⁵) (a = 1, 2), so B_s = ψ₁b_{1,s} + ψ₂b_{2,s}; Proposition `prop:closed` as identities
  in R⟦x⟧ for every commutative ring: Σ_{r≤3} c_{α,r}E(x⁵)³G^{1−r}H^{r−2}F(ζ,x)·B_{4−r} = K·E(x⁵)⁵F(ζ,x) with
  K = ψ₂c₀ + (ψ₁−ψ₂)c₁ + (ψ₁+ψ₂)c₂ + ψ₁c₃; F(ζ,x) = E(x)(G(x⁵) + (ζ+ζ⁻¹)xH(x⁵)) when 1 + ζ + … + ζ⁴ = 0; and
  [x^n] K·E(x⁵)⁵(G(x⁵) + (ζ+ζ⁻¹)xH(x⁵)) = 0 for n ≡ 2, 3, 4 (mod 5). Axioms: standard (`lean-pi/axioms_giro77.log`).
  Statements checked in exact arithmetic (`scripts/k84/propR_check.py`: T_a to q³⁹⁹, 0 mismatches; the identities to x¹⁹⁹ in
  F_P for two primes P ≡ 1 (mod 5) and α = 1…4, 0 mismatches; negative controls: 56 mismatches for T_a, 160 for propR, 113
  for propR_closed; propR_vanish holds for every K and ζ, so it has no negative control, and 80 coefficients at
  n ≡ 0, 1 are nonzero).

- `Pi.coeff_Tk`, `Pi.Bser_eq`, `Pi.lemmaK_Bser` (`Pi/Bj.lean`, round 77): the coefficient of q^t in S(a,b) − S(5−a,5−b) as a
  sum over the divisors of t; B_j(q) = Σ_{5∤t}(Σ_{k|t} ψ_j(k))q^t (ψ_j odd modulo 5, any values ψ₁, ψ₂ in any commutative
  ring) equals ψ₁T₁ + ψ₂T₂; hence Lemma `lem:Bdiss` from the definition of B_j: B_j = Σ_{s=1}^4 q^s B_s(q⁵). Axioms: standard.
  Checked in F_P (two primes) to q³⁹⁹: 0 mismatches; with ψ not odd (ψ(3) = +ψ₂): 218 mismatches.

- `Pi.Aser_dissect`, `Pi.Bser_dissect`, `Pi.Vser_eq`, `Pi.Vser_div`, `Pi.Vser_vanish` (`Pi/Vdef.lean`, round 77): A_α(q) =
  Σ_c ζ^{Q(c)} q^{|κ(c)|} over the n-vectors (`Aser`, with `coreSet`), V(q) = Σ_M [q^{5M+4}](A_αB_j) q^M (`Vser`) as in
  Step 2 of the proof of Theorem C125; then A_α = Σ_r q^r A_r(q⁵) with A₄ = 0, B_j = Σ_s q^s B_s(q⁵), V = K E(x⁵)⁵F(ζ,x),
  V/E = K E(x⁵)⁵(G(x⁵) + (ζ+ζ⁻¹)xH(x⁵)) and [x^K]V/E = 0 for K ≡ 2, 3, 4 (mod 5), in every commutative ring with ζ⁵ = 1,
  1 + ζ + … + ζ⁴ = 0, for any odd ψ. Axioms: standard and the ten `native_decide` of the certificates. Checked directly
  from the definitions in F_P (`scripts/k84/vdef_check.py`, two primes, α = 1…4, to x²⁹: 0 mismatches; ψ not odd: 30).

- `Pi.psiJ_eq`, `Pi.BserJ_eq`, `Pi.VserJ_div`, `Pi.VserJ_vanish` (`Pi/Psi.lean`, round 77): with ψ_j(r) = Σ_v e_r(v)ξ^v, e_r the
  table of Lemma N (`exc`, the same definition as in `lean/Crank/K125/LemmaN.lean`) and ξ = ω^j: ψ(1) = 1, ψ(2) = 1 + ξ² + ξ³,
  ψ(3) = −ψ(2), ψ(4) = −1; hence the statements above with the values of the article. Axioms: standard (`psiJ_eq`,
  `BserJ_eq`) and the ten `native_decide` (`VserJ_*`).

- `Pi.neck_sum`, `Pi.VserJ_coeff`, `Pi.step2_model` (`Pi/Neck.lean`, with Lemma N copied to `Pi/LemmaN.lean`, round 77): for
  5 ∤ k, Σ ξ^{Q(m)} over the canonical necklaces with k parts is ψ_j(k); [x^M]V is the sum of ζ^{Q(c)}ξ^{Q(m)} over the
  tuples (n-vector c, k | t parts of size t/k, necklace m) with |κ(c)| + t = 5M + 4, 5 ∤ t; and
  Σ_{M+p=K} [x^p](1/E)·[x^M]V = 0 for K ≡ 2, 3, 4. Axioms: standard (`neck_sum`, `VserJ_coeff`) and the ten `native_decide`
  (`step2_model`). Checked with the necklaces enumerated (`scripts/k84/vdef_check.py`, (e): 0 mismatches for M < 8 and three
  pairs (α, j); wrong ψ₂: 7).

- `Abacus.isCore_iff_flush`, `Abacus.isCoreExact_iff_flush`, `Abacus.Phi_charge`, `Abacus.size2_Phi`,
  `Abacus.Phi_bijective`, `Abacus.coresOfSize` (`Pi/Abacus.lean`, round 78): **GKS 1990, Bijection 2**. Partitions are
  Mathlib `YoungDiagram`s, the hook length is rowLen − j + colLen − i − 1, the β-set with r ≥ ℓ beads is
  {λᵢ + r − 1 − i}. A partition has no hook length divisible by 5 (equivalently, none equal to 5) iff its β-set is flush
  (b ∈ B, b ≥ 5 ⇒ b − 5 ∈ B); the charges n_a = #(beads on runner a) − m with 5m ≥ ℓ beads do not depend on m (the
  article's convention B = 5⌈ℓ/5⌉ included); 2|κ| = size2(n) = 5Σnᵢ² + 2Σ i nᵢ; and the charge map is a bijection from
  the 5-cores onto `C4` (vectors with Σ nᵢ = 0), hence from the 5-cores of size n onto {c : size2 c = 2n}. Standard
  axioms (`lean-pi/axioms_giro78.log`). Checked from scratch on all 215 308 partitions of n ≤ 40
  (`scripts/k85/gks_bij_check.py`: 614 cores, 0 mismatches, counts equal to E(q⁵)⁵/E(q); negative controls: reversed charges
  fail the size formula on 563 cores, t = 4 on 779 partitions).

- `Abacus.sum_coreSet_eq`, `Abacus.mem_coresN` (round 78): every sum over the n-vectors of `coreSet N r` is the sum over
  the 5-cores κ with 8(|κ|+1) = N and lin(Φκ) ≡ r (the bridge between the two descriptions). `Abacus.littlewood_bijective`,
  `card_eq_core_add_quot`, `core_eq`, `quot_eq`, `Phi_core` (`Pi/Littlewood.lean`, round 78): **Littlewood's
  decomposition**, λ ↦ (5-core, 5-quotient read on runner a = β mod 5) is a bijection from all partitions onto
  (5-cores) × (partitions)⁵, |λ| = |κ| + 5Σ|λ_a|, independent of the number 5m ≥ ℓ of beads, and the core has the charges
  of λ. Standard axioms. Checked against the abacus of the certificates (`scripts/clib.py`) on all 28 629 partitions of
  n ≤ 30 (`scripts/k85/littlewood_check.py`: 0 mismatches, counts core × quotient = p(n); reversed runners change the
  quotient on 25 924 partitions).

- `Free.sigma_mem`, `Free.size_sigma`, `Free.sigma_pow_five`, `Free.sigma_pow_ne` (`Pi/Free.lean`, round 78): **Lemma
  `lem:free`** on the multiplicity vectors T n : ZMod 5 → ℕ of a fixed set S of part sizes: σ₁ maps X to X, preserves |T|
  and the sizes, σ₁⁵ = id, σ₁^r has no fixed point for 5 ∤ r. Standard axioms. Checked on the actual 5-tuples of
  partitions with the article's description (`scripts/k85/free_check.py`: 41 350 tuples of X with |T| ≤ 12, 0 mismatches;
  without the rotation of the components σ₁ leaves X on 34 465).

- `Pi.size2_thetaC`, `Pi.crank_thetaC`, `Pi.thetaInv_thetaC`, `Pi.thetaC_thetaInv`, `Abacus.thetaCores`
  (`Pi/Theta5.lean`, round 78): **step 1 of Proposition `prop:AB`**. The maps θ_i of GKS 1990 (article §2) on `C4`, with
  the explicit inverse (denominator 5): θ_i is a bijection from the vectors with size2 = 2m onto those with
  size2 = 2(5m+4) and crank ≡ 3i, hence from the 5-cores of m onto the 5-cores of 5m+4 of crank 3i; `Pi.card_vecs_5m4`: #(vectors of size 5m+4) = 5·#(vectors of size m), i.e. a₅(5m+4) = 5a₅(m) through `coresOfSize`. Standard axioms.
  Checked on the actual cores (`scripts/k85/theta_check.py`, m ≤ 6: images equal to the crank classes, a₅(5m+4) = 5a₅(m)).

- `Pi.genFun_mul_E1s`, `Pi.coeff_invE`, `Pi.step2_count` (`Pi/PartGF.lean`, round 78): **1/E = Σ p(n) xⁿ**. From
  Mathlib's `Nat.Partition.genFun` and its product formula (the case p(n) is a TODO in Mathlib): genFun · E1s = 1 in
  ℤ⟦X⟧, so coeff n invE = #(partitions of n) in every commutative ring; with it the convolution of `step2_model` is a sum
  over partition counts (`step2_count`, axioms of `step2_model`: standard plus the ten `native_decide`; the other two:
  standard). Checked: `scripts/k85/partgf_check.py`.

- `Abacus.five_contentCount`, `contentCount_core`, `garvanC1_eq`, `garvanC1_crank` (`Pi/Garvan1.lean`, round 79): with r_k
  the number of cells of content j − i ≡ k (mod 5), 5r_k = |λ| + Σ_q ε(q − k)n_q (Proposition `prop:Sigma`, Step 1),
  r_k(λ) = r_k(κ) + w, and Garvan's first coordinate c₁ = 2r₁ − r₂ + r₃ − 2r₄ = −n₀ + n₁ + n₃ − n₄ ≡ crank κ exactly.
  `Abacus.garvanS_eq`, `garvanC3_mod`, `garvanCell_of_not_dvd`, `garvanCell_of_dvd` (`Pi/Garvan2.lean`): s(λ) = w exactly
  (s = 0 on cores), c₃ of Garvan's (3.7), with the last floor read as the level of the dummy bead (the reading of the
  Remark on the explicit rule), satisfies c₃ ≡ Σ_a a|Q_a| (Garvan's Lemma 2.1 with c₃(κ) = 0); the cell of Garvan's
  Theorem 3.4 (`garvanCell`) is (crank κ, Σ_a a|Q_a|) for 5 ∤ w and (crank κ, n₂) for 5 | w. `Abacus.card_garvanCell_cores`
  (`Pi/Garvan33.lean`): **Garvan's Theorem 3.3** in the form used, every cell has a₅(m) of the 5-cores of 25m + 24, through
  n₂(θ_iκ′) ≡ crank κ′ + e_i, e = (0, 4, 2, 3, 1). `Abacus.cellEquiv` (`Pi/PropAB.lean`): **Proposition `prop:AB` as a
  bijection**, for n = 25K + 24 the Garvan cell (a, b) is in bijection with A_b ⊔ B (λ ↦ (γκ, Q) for 5 ∤ w, (γ²κ, Q) for
  5 | w). `Abacus.rho`, `fibreEquiv` (`Pi/PropD.lean`): ρ_b : A_b ≃ A₀, and **Proposition `prop:D`(a) fibre by fibre**,
  {λ ∈ cell (a, b) : T(λ) = v} ≃ t_A⁻¹(v) ⊔ t_B⁻¹(v) for any statistics t_A on A₀ and t_B on B. `Pi.five_card_fibre_fB2/3/4` (`Pi/PropB.lean`):
  the affine part of Proposition `prop:B`, g(x) = (Ax + b)/5 preserves the pairs of cores of total T ≡ 2, 3, 4, is
  injective and satisfies f∘g ≡ f + 1, so f is equidistributed on these pairs. Standard axioms
  `Abacus.tBEquiv`, `fibreEquivB` (`Pi/PropBrot.lean`, `Pi/PropBfull.lean`): the whole statistic t_B of Proposition
  `prop:B` (the explicit rotation statistic k⁻¹ Σ_{i : Q_i = S*} i of a non-constant Q, `Abacus.rotStat`, computable, f(κ'', ρ₀) for Q = (R, …, R) through R ↔ (ρ₀, S)), whose five fibres
  on B are in bijection for M ≡ 2, 3, 4; plugged into Proposition `prop:D`(a), each fibre of T is t_A⁻¹(v) ⊔ t_B⁻¹(w).
  `Pi.crank_iff_charSum` (`Pi/Crank5.lean`): the crank criterion of the section «Rank, crank, equidistribution», s is
  equidistributed modulo 5 on a finite set if and only if Σ μ^{s(x)} = 0, μ a primitive fifth root of unity.
  (`lean-pi/axioms_giro79.log`, `axioms_giro79b.log`). Checked from the definitions (`scripts/k86/`): content formulas on 57 258 (partition,
  number of beads) pairs, s, c₃ and the cell against the independent implementation `toolkit/ctk.py` on all 28 629
  partitions of n ≤ 30 (the printed floor fails on 23 202), the 25 classes on cores of 24, 49, 74, and the map of
  `cellEquiv` on all partitions of 24 and 49 (injective on every cell, image A_b ⊔ B enumerated separately).

**Not formalized** (single list in `lean-pi/README.md`): (1) closed in round 74: the counts of all eight identities are ε times the coefficients of X^{8(r+1)}P_H(X⁴⁰) and
X^{8(r+1)+40}(P_G/x)(X⁴⁰) in ℤ⟦X⟧ (`cores_series_PHG`); (2) and (3) closed in round 75: Step 1 (`Pi.step1`) and the constants c_{α,r} with the theorem for r ≤ 3 (`Pi.adiss`); (4) closed in rounds 76–77: Lemma `lem:Bdiss` from the definition of B_j and Proposition `prop:closed` as series identities (`Pi.lemmaK_Bser`, `Pi.propR`); (5) the reduction of Steps 1–2 of Theorem C125: the identification of R₁(K) with the tuples of `Pi.VserJ_coeff` and a partition π (through Φ of `prop:AB`, Proposition D(a)); formalized in round 78: the 5-core ↔ n-vector bijection, Littlewood's decomposition, the free action of Lemma `lem:free`, step 1 of `prop:AB` (θ_i on cores) and the count of π by the coefficients of 1/E (`Pi.coeff_invE`, `Pi.step2_count`); formalized in round 79: Garvan's cell (Proposition Σ, Steps 1–2, Garvan 2001 Thm 3.3), Proposition `prop:AB` as the bijection cell ≃ A_b ⊔ B and Proposition D(a) fibre by fibre; formalized in round 80: the equidistribution on the model, `Pi.model_equi` (for α, j ≢ 0 and K ≡ 2, 3, 4 the five classes of L = αQ(c) + jQ(m) contain the same number of model tuples (c, k, m, π) of R₁(K), from `Pi.step2_count` and the crank criterion; axioms: standard plus the ten `native_decide` of the theta certificates), and the statistic of the free action (`Pi/OrbitStat.lean`, `Pi/FreeStat.lean`: with the order of Remark `rem:C125rule`, s(σ₁T) = s(T) + 1 and the five fibres of s on X are in bijection, `Free.freeStat_sigma`, `Free.freeFibreEquiv`, standard axioms); formalized in round 80, closing item (5): **the whole of Theorem C125**, `TA.C125` (`Pi/C125.lean`): for n = 25K + 24 with K ≡ 2, 3, 4 (mod 5) and α, j ≢ 0, 125 · #{λ ⊢ n : crank₁₂₅(λ) = c} = p(n) for every c ∈ (ℤ/5)³, on Mathlib's Young diagrams, with p(n) = `Fintype.card (Nat.Partition n)`; the chain is `Pi/Diag.lean` (a 5-tuple as (T, π), π the common parts), `TA.freeFibreA` (σ₁ lifted to A₀), `TA.rEquiv`/`card_rFibre`/`card_modelSet` (the one-size part of A₀ is the model of R₁(K)), `TA.card_tA` (t_A equidistributed on A₀), `TA.card_class` (all 125 classes equinumerous, with `fibreEquivB`); axioms: standard plus the ten `native_decide` of the theta certificates (`lean-pi/axioms_giro80c.log`); the definitions are `noncomputable` in Lean (inverses in ℤ/5, Littlewood's β-set inverse by `Classical.choose` of a unique object), the rule is the explicit one of Remark `rem:C125rule`; command `lake build Pi Pi.C125Axioms`; the reading of Garvan's last floor is forced by Theorem 3.4 alone (`scripts/k86/printed_equi_check.py`: 25 cells of 63 and 6 941 at n = 24, 49, against 56–72 and 6 925–6 961 with the printed floor);
(6) closed in round 78: the bijection between 5-cores and n-vectors (GKS 1990), `Abacus.Phi_bijective` (below); (7) closed in round 75 on the n-vectors: the component A₄ = 0 (`Pi.lemmaA4`, two certificates with right-hand side zero).

## Lean formalization of Corollary 1.2, the crank for the gap (17/12/2026)

Project `lean-gap/` (file `Gap/Main.lean`, `README.md`). It imports `Crank.TR.Main` from `lean/` and
`Pi.C125` from `lean-pi/`, which share Mathlib `v4.36.0` and the same `packagesDir`, and joins them in two steps:

- `Gap.F_equi`: `TA.C125` read on `Nat.Partition n` through `Abacus.youngEquivPartition`, with the 125 values of
  crank₁₂₅ coded as 0, …, 124 (`Gap.enc`, `Gap.dec`; the coding is a bijection decided by the kernel);
- `Gap.gap125`: the transfer theorem in the form without certificates (`Crank.TR.equi_pow`, T = 5³, z(T) = 125, with
  `Crank.CA.sig_words`). For n = 125K + 124, α, j ≢ 0 (mod 5) and i < 125:
  125 · #{x ∈ E_n : s_σ(x) = i} = F(n+1) − p(n), with σ the coded crank₁₂₅ of Ψ(y);
- `Gap.E_len`: |E_n| + p(n) = F(n+1) (standard axioms); `Gap.dvd_gap`: 125 ∣ F(n+1) − p(n).

Axioms of `Gap.gap125` (`lean-gap/lake_axioms.log`): `propext`, `Classical.choice`, `Quot.sound` and the ten `native_decide`
evaluations of the theta certificates (`Pi.cert0G` … `Pi.cert4H`), the same as `TA.C125`. The form `equi_parts` of the
transfer theorem is not used: through `Adm` it would add the eight certificates of Theorem CA for 7 and 11. Command:
`lean-gap/lake_check.sh` (`lake build Gap`, 18 492 jobs, then `lake env lean Gap/Main.lean`; logs
`lake_build.log`, `lake_axioms.log`, 19/12/2026), exit 0, no `sorry`; it compiled only `Gap.Main`, every import in `lean/` and `lean-pi/` being up to date
after the rebuild of `lean/` the same morning. The quicker `check.sh` (17/12/2026, `axioms.log`) gives the same axioms
but compares only the dates of the oleans, so the reference is the Lake run.

## On the use of artificial intelligence

The work was done with neural-network language models inside an automated research pipeline designed and supervised
by the author: models run locally on the author's machines for bulk and repetitive work (enumerations, scans of large
outputs), and commercially provided models (Anthropic) for the mathematical reasoning, the search strategy, the code
and the drafting. The search ran in rounds, each with a stated target, its own programs and an outcome recorded in
exact arithmetic, and each followed by an adversarial pass by a separate model instance whose task is to find the
error rather than confirm the result; its objections are answered one by one in the sources. Every computational
claim is reproducible from the deposited code and carries the exact range over which it was checked. The models are
not authors: the author set the goal and the strategy, accepted or rejected each step, and is responsible for the
content, including the correctness of the proofs and the computations.
