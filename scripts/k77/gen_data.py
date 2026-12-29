"""Riga 12, L15 in Lean: scrive L15/Data<n>.lean (zeri del livello 5 e rette del livello 25) da lines25_<n>.json.
Uso: gen_data.py <n>"""
import sys, json, re
n = int(sys.argv[1])
base = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '')
d = json.load(open(f'{base}/scripts/k77/lines25_{n}.json'))
src = open(f'{base}/lean-l15/L15/Cert5N{n}.lean').read()
zline = next(l for l in src.split('\n') if l.startswith(f'def Z{n}'))
def arr(xs):
    return '#[' + ', '.join('[' + ', '.join(map(str, x)) + ']' for x in xs) + ']'
Ms = '#[' + ', '.join('[' + ', '.join('[' + ', '.join(map(str, r)) + ']' for r in o['M']) + ']' for o in d['lines']) + ']'
out = f'''import L15.Final
/-! # L15 at n = {n}: data of the certificate

`Z{n}`: zeros of the 32 reduced level-5 DFTs (from the C run, `scripts/k13`). `Ls{n}`, `jss{n}`, `dds{n}`, `Ms{n}`: the
{len(d['lines'])} lines through them (`scripts/k77/lines25.py`, `gen_data.py`). -/
namespace L15

{zline}

def Ls{n} : Array (List ℕ) := {arr([o['L'] for o in d['lines']])}

def jss{n} : Array (List ℕ) := {arr([o['js'] for o in d['lines']])}

def dds{n} : Array (List ℕ) := {arr([o['dd'] for o in d['lines']])}

def Ms{n} : Array (List (List ℕ)) := {Ms}

theorem cov{n} : coverOK Z{n} Ls{n} = true := by native_decide

theorem lines{n} : linesOK Ls{n} jss{n} dds{n} Ms{n} = true := by native_decide

set_option maxRecDepth 100000 in
theorem size{n} : Ls{n}.size = {len(d['lines'])} := by rfl

end L15
'''
open(f'{base}/lean-l15/L15/Data{n}.lean', 'w').write(out)
c = open(f'{base}/lean-l15/L15/Cert5N{n}.lean').read()
c = c.replace('import L15.Lev5', f'import L15.Data{n}').replace(zline + '\n', '')
open(f'{base}/lean-l15/L15/Cert5N{n}.lean', 'w').write(c)
