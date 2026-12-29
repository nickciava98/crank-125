import sys
sys.path.insert(0, sys.argv[3])
import s_py
t, n = int(sys.argv[1]), int(sys.argv[2])
captured = {}
orig = s_py.run
def run_capture(t, n):
    import hashlib
    class H:
        def __init__(self): self.parts = []
        def update(self, b): sys.stdout.buffer.write(b)
        def hexdigest(self): return "-"
    real = hashlib.sha256
    hashlib.sha256 = H
    try:
        return orig(t, n)
    finally:
        hashlib.sha256 = real
run_capture(t, n)
