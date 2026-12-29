import sys, time
from multiprocessing import Pool
from leggi import brute, kf_dp, krw_gks, cores_upto

def job(args):
    n, which = args
    return n, which, brute(n, which)

if __name__ == "__main__":
    NF, NR = int(sys.argv[1]), int(sys.argv[2])
    cores = cores_upto(max(NF, NR))
    jobs = [(n, "F") for n in range(0, NF + 1)] + [(n, "R") for n in range(0, NR + 1)]
    jobs.sort(key=lambda x: -x[0])
    bad = 0
    with Pool(4) as P:
        for n, which, law in P.imap_unordered(job, jobs):
            other = kf_dp(n) if which == "F" else krw_gks(n, cores)
            ok = dict(law) == dict(+other)
            if not ok:
                bad += 1
            print(f"n={n} {which} celle={len(law)} tot={sum(law.values())} {'OK' if ok else 'DIVERSO'}", flush=True)
    print("DIVERGENZE:", bad)
