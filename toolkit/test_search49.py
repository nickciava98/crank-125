"""Garvan 49 plane rediscovered in every piece s mod 7 at n = 47 (rest of test_search.py for t = 7).
Run: python3 test_search49.py"""
import sys
import time
from test_search import found, check, FAIL

t, n = 7, 47
c1 = tuple(x % t for x in (0, 5, -1, -1, 1, 1, -5)) + (0,)
c2 = tuple(x % t for x in (0, 0, 0, 1, 4, -4, -1)) + (0,)
w = (0,) * t + (1,)
t0 = time.time()
for piece in [int(x) for x in sys.argv[1:]] or range(t):
    nb, nh = found(t, 2, 'rw', n, piece, [c1, c2] if piece == 0 else [c1, w])
    check('t=7 n=47 piece %d: Garvan plane among the %d planes found' % (piece, nb), nh == 1, nh)
print('time %.0f s, failures %d' % (time.time() - t0, len(FAIL)))
sys.exit(1 if FAIL else 0)
