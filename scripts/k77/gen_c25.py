"""Riga 12, L15 in Lean: scrive i certificati di livello 25 a gruppi e il teorema finale a n.
  L15/C25N<n>G<g>.lean   native_decide di cert25cnt (tabelle di K rette in una passata, loro FFT, zeri in F_P,
                         conteggi esatti mod 25 dei candidati in una seconda passata)
  L15/FinalN<n>.lean     L15_<n>_final, senza ipotesi (via L15_of_certs2)
Uso: gen_c25.py <n> <K> [g0]: i gruppi g ≥ g0 nella forma veloce (cert25cntG di L15.Fast25b: tabelle con i residui
mod 25 calcolati una volta, FFT in loco su tabelle estratte; picco misurato su G5 a 99: 13,8 GB come la forma originale; uguale a cert25cnt per cert25cntG_eq), quelli sotto g0 non si riscrivono
(sono già compilati nella forma originale). Poi: lake build L15.C25N<n>G<g> (in parallelo quanto la RAM permette: ≈ 14 GB per gruppo
ciascuno), infine lake build L15.FinalN<n>."""
import sys
n, K = int(sys.argv[1]), int(sys.argv[2])
g0 = int(sys.argv[3]) if len(sys.argv) > 3 else 0
D = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/')
N = sum(1 for l in open(D + f'scripts/k77/lines25_{n}.txt') if l.strip())
L = D + 'lean-l15/L15/'
G = (N + K - 1) // K
for g in range(g0, G):
    open(L + f'C25N{n}G{g}.lean', 'w').write(f'''import L15.Fast25b
import L15.Data{n}
/-! # L15 at n = {n}: level 25 and exact counts for the lines {g * K}..{min(N, g * K + K) - 1} (`native_decide`) -/
namespace L15

theorem c25N{n}G{g} : cert25cnt {n} (Ls{n}.extract {g * K} {g * K + K}) (dds{n}.extract {g * K} {g * K + K}) = true := by
  rw [← cert25cntG_eq]; native_decide

end L15
''')
imports = '\n'.join([f'import L15.Cert5N{n}'] + [f'import L15.C25N{n}G{g}' for g in range(G)])
cases = ', '.join(f'c25N{n}G{g}' for g in range(G))
open(L + f'FinalN{n}.lean', 'w').write(f'''{imports}
/-! # L15 at n = {n}, checked by Lean: no `a·S + k` is equidistributed mod 125 on the partitions of {n} -/
namespace L15

set_option maxRecDepth 100000 in
theorem dds{n}_size : dds{n}.size = Ls{n}.size := by rw [size{n}]; rfl

theorem L15_{n}_final (a : Fin 15 → ℤ) (k : ℤ) : ¬ Equi (fun l => sa a l + k) (Pn {n}) :=
  L15_of_certs2 {n} {K} (by norm_num) Z{n} Ls{n} jss{n} dds{n} Ms{n} dds{n}_size rel{n} cert{n} cov{n} lines{n} (by
    rw [size{n}]
    intro g hg
    interval_cases g
    exacts [{cases}]) a k

end L15
''')
print(f'n={n}: {N} rette, {G} gruppi da {K}, file in {L}')
