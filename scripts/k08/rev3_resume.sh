# Completes the right-to-left s = 3 search at n = 124 (parts 0..2 of 3), after k09b frees its core.
cd "$(dirname "$0")"
while pgrep -f k09b_chunk >/dev/null; do sleep 30; done
for p in 0 1 2; do K08_REV=1 python3 k08_resume.py 124 3 $p 3 k08_out_124_rev_s3_p$p; done
echo REV3 DONE > rev3.done
