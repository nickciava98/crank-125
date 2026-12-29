# Resume k08_search3 for (n, s, part, parts): skips the delta tables already printed in the output file, appends the rest.
import os, sys, time, re
os.environ.setdefault("K08_REV", "")
import k08_search3 as K
n, s, part, parts, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
done = set(re.findall(r"delta=(\[\[.*?\]\])", open(out).read())) if os.path.exists(out) else set()
t0 = time.time()
with open(out, "a") as f:
    for dl in K.canonical(s)[part::parts]:
        delta = [[dl[2*q], dl[2*q+1]] for q in range(s)]
        if str(delta) in done: continue
        r = K.run_delta(n, s, delta)
        print(f"s={s} delta={delta}: mod5 {len(r[0])}, mod25 {len(r[1])}, mod125 {len(r[2])}  [{time.time()-t0:.0f}s, resumed]", file=f, flush=True)
        for a, fv in r[2][:5]: print("    CRANK?", a, fv, file=f, flush=True)
    print("resumed part done", file=f, flush=True)
