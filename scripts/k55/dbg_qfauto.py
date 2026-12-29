"""k55: diagnostica di qfauto su un V (stderr di gp)."""
import sys, subprocess
con = sys.argv[1]
sys.argv = ["x", str(len(con.split(";")[0].split(","))), con, "dbg"]
exec(open("k55/kstabc2.py").read().split("out = subprocess.run")[0])
r = subprocess.run(["gp", "-q", "-f"], input=f"a=qfauto({gram});print(a[1])\n", capture_output=True, text=True)
print("STDOUT", r.stdout[:300]); print("STDERR", r.stderr[:1500])
