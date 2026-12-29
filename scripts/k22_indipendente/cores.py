"""t-cores via charge vectors on a t-runner abacus with B = t*M beads."""
import itertools


def core_from_counts(k, t):
    B = sum(k)
    beta = sorted([r + t * m for r in range(t) for m in range(k[r])], reverse=True)
    return tuple(x for x in (beta[i - 1] + i - B for i in range(1, B + 1)) if x > 0)


def core_size(k, t):
    B = sum(k)
    sb = sum(r * k[r] + t * k[r] * (k[r] - 1) // 2 for r in range(t))
    return sb - B * (B - 1) // 2


def cores_up_to(t, N, R):
    """all t-cores of size <= N, charges |n_r| <= R; returns dict size -> list of cores, and max |n| used"""
    M = R + 1
    out = {}
    maxabs = 0
    for ns in itertools.product(range(-R, R + 1), repeat=t - 1):
        last = -sum(ns)
        if abs(last) > R:
            continue
        n = list(ns) + [last]
        k = [M + x for x in n]
        sz = core_size(k, t)
        if sz <= N:
            out.setdefault(sz, []).append(core_from_counts(k, t))
            maxabs = max(maxabs, max(abs(x) for x in n))
    return out, maxabs


def core_counts(t, N, R=8):
    out, maxabs = cores_up_to(t, N, R)
    assert maxabs < R
    return {n: len(out.get(n, [])) for n in range(N + 1)}
