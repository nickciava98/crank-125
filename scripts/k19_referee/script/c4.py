import itertools, math
s=5; tot=0
for dl in itertools.product(range(s),repeat=2*s):
    seen=1; st=[0]
    while st:
        q=st.pop()
        for r in (dl[2*q],dl[2*q+1]):
            if not seen>>r&1: seen|=1<<r; st.append(r)
    if seen==31: tot+=1
print(s, tot//24, tot%24)
