"""Import closure of Gap/Main.lean in ../lean and ../lean-pi: every .olean must be newer than its .lean.

Usage: python3 stale_check.py   (exit 1 and the list of stale modules if any)
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOTS = [os.path.join(HERE, "..", "lean"), os.path.join(HERE, "..", "lean-pi")]


def locate(mod):
    rel = mod.replace(".", "/")
    for r in ROOTS:
        src = os.path.join(r, rel + ".lean")
        if os.path.exists(src):
            return src, os.path.join(r, ".lake", "build", "lib", "lean", rel + ".olean")
    return None, None


def imports(path):
    out = []
    for line in open(path, encoding="utf-8"):
        m = re.match(r"\s*import\s+(.+)", line)
        if m:
            out += m.group(1).split()
        elif line.strip() and not line.startswith(("--", "/-", "import", "prelude")) and out:
            break
    return out


seen, stale, todo = set(), [], imports(os.path.join(HERE, "Gap", "Main.lean"))
while todo:
    mod = todo.pop()
    if mod in seen:
        continue
    seen.add(mod)
    src, ol = locate(mod)
    if src is None:
        continue
    if not os.path.exists(ol) or os.path.getmtime(ol) < os.path.getmtime(src):
        stale.append(mod)
    todo += imports(src)
local = [m for m in seen if locate(m)[0]]
print(f"modules of lean/ and lean-pi/ in the closure: {len(local)}; stale: {len(stale)}")
for m in sorted(stale):
    print("  stale:", m)
sys.exit(1 if stale else 0)
