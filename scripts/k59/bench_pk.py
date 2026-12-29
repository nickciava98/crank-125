"""pk.c vs pk2.c: same hits on random data (plus planted zeros), and speed."""
import ctypes, time, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
q1, q2, K = 16369, 16193, 11
rng = np.random.default_rng(1)
na, nb = 2003, 30011
T1 = rng.integers(0, q1, (na, K)).astype(np.uint32); T2 = rng.integers(0, q2, (na, K)).astype(np.uint32)
W1 = rng.integers(0, q1, (nb, K)).astype(np.int64); W2 = rng.integers(0, q2, (nb, K)).astype(np.int64)
# plant zeros: make W[b] orthogonal to T[a] for some pairs in both primes
for (a, b) in [(0, 0), (5, 77), (1999, 30010), (1000, 12345)]:
    for T, W, q in ((T1, W1, q1), (T2, W2, q2)):
        s = int(T[a, :-1].astype(np.int64) @ W[b, :-1]) % q
        W[b, -1] = (-s * pow(int(T[a, -1]), -1, q)) % q
W1t = np.ascontiguousarray(W1.T.astype(np.uint32)); W2t = np.ascontiguousarray(W2.T.astype(np.uint32))
ref = set()
V1 = (T1.astype(np.int64) @ W1.T) % q1; V2 = (T2.astype(np.int64) @ W2.T) % q2
for a, b in zip(*np.nonzero((V1 == 0) & (V2 == 0))): ref.add((int(a), int(b)))
for lib in ("pk.so", "pk2.so", "pk3.so"):
    L = ctypes.CDLL(os.path.join(HERE, lib)); L.pairtest.restype = ctypes.c_long
    L.pairtest.argtypes = [ctypes.c_int, ctypes.c_long, ctypes.c_long] + [ctypes.c_void_p] * 4 + [ctypes.c_uint32] * 2 + [ctypes.c_void_p, ctypes.c_long]
    buf = np.zeros(2 * 100000, dtype=np.int64); t0 = time.time()
    nh = L.pairtest(K, na, nb, T1.ctypes.data, T2.ctypes.data, W1t.ctypes.data, W2t.ctypes.data, q1, q2, buf.ctypes.data, 100000)
    dt = time.time() - t0
    got = {(int(x), int(y)) for x, y in buf[:2 * nh].reshape(-1, 2)}
    print(lib, nh, got == ref, f"{na * nb / dt / 1e9:.2f} Gpairs/s")
print("reference", sorted(ref))
