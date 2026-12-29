"""k55: riassunto dei V intermedi. Per ogni V (vint_<i>_<caso>.json) e ogni classe calcolata: stabilizzatore del centro,
mosse utili (ordine 5 con f), e se la classe contiene un nodo di X' (tutti i residui in 0..3; per kappa' anche r <= 3).
Esito cercato: nessuna classe con un nodo di X' ha uno stabilizzatore divisibile per 5."""
import glob, json, itertools, re

P = 5
jobs = {}
for f in ("k55/vint_jobs.txt", "k55/vint_jobs2.txt"):
    for line in open(f):
        i, name, con, filt = line.split()
        jobs[int(i)] = (name, [[int(a) for a in r.split(",")] for r in con.split(";")], filt)
bad = 0; done = 0; tot_cls = 0; mosse = 0
for i in sorted(jobs):
    name, CON, filt = jobs[i]
    fn = f"k55/vint_{i}_{name}.json"
    try: R = json.load(open(fn))
    except FileNotFoundError:
        print(f"{i:2d} {name:4s} {';'.join(','.join(map(str, r)) for r in CON)}: NON FINITO"); continue
    done += 1
    nb = len(CON[0])
    xcls = set()
    for l in itertools.product(range(4), repeat=nb):
        xcls.add(tuple(sum(a * b for a, b in zip(r, l)) % P for r in CON))
    n5 = [k for k, v in R.items() if v["stab"] % 5 == 0]
    nx = [k for k in n5 if eval(k) in xcls]
    ng = sum(1 for k, v in R.items() if v["good"])
    tot_cls += len(R); mosse += len(n5)
    bad += len(nx)
    print(f"{i:2d} {name:4s} {';'.join(','.join(map(str, r)) for r in CON)}: classi {len(R)}, stab div. 5: {len(n5)} "
          f"(con mosse utili {ng}), di cui con un nodo di X': {len(nx)}; stabilizzatori {sorted({v['stab'] for v in R.values()})}")
print(f"\nV finiti {done}/{len(jobs)}; classi calcolate {tot_cls}; classi con mosse di ordine 5: {mosse}; "
      f"classi con un nodo di X' e una mossa: {bad}")
