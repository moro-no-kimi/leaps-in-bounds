"""Independent parity-section checks on actual words; no invocation of a 54-only bound on smaller codes."""
from itertools import combinations
from pathlib import Path
from collections import Counter
C=Counter();J=range(25)
def test(W,S):
    n=len(W); m=sum(1<<a for a in S)
    assert len({(v&m).bit_count()%2 for v in W})<=1
    u=[n-2*sum(v>>a&1 for v in W) for a in J]
    val=sum(a*a for a in u)+sum(u[a]**2 for a in S)+2*n*n
    assert val<=96*n
    C['sections']+=1
    if n==48:assert not any(u);C['full48']+=1
    if n==47:assert all(abs(t)==1 for t in u);C['near47']+=1
    if n in (47,48) or C['sections']%101==0:
        X=[[1-2*(v>>a&1) for a in J] for v in W]
        mix=sum(sum(x[a]*x[b] for x in X)**2 for a in S for b in J if b not in S)
        assert val+mix<=96*n
        C['mixed']+=1
        if n in (47,48):assert mix==66*(n%2) and val+mix==96*n

def check(W):
    assert all(0<=w<2**25 and not w.bit_count()%2 for w in W)
    assert min((a^b).bit_count() for a,b in combinations(W,2))>=12
    if len(W)==52:C['full52']+=1
    for S in combinations(J,3):
        m=sum(1<<a for a in S)
        for p in range(2):test([v for v in W if (v&m).bit_count()%2==p],S)
    for a,b in combinations(W,2):
        if (a^b).bit_count()!=22:continue
        C['edge22']+=1
        S=[k for k in J if not ((a^b)>>k&1)]
        U=[v for v in W if v not in (a,b) and 14 not in ((v^a).bit_count(),(v^b).bit_count())]
        for v in U:assert sum((a^v)>>k&1 for k in S)%2==1
        test(U,S);C['open']+=len(U)
R=[int(w,2) for w in Path('control-52.txt').read_text().split()];assert len(R)==52
for site in (0,12,24):check([v^((v.bit_count()%2)<<site) for v in R])
# Four even parity classes on three coordinates. Doubled 11-site simplex in the free coordinates.
A=[0]+[sum(1<<j for j in range(11) if pow((j-i)%11,5,11)!=1) for i in range(11)]
assert all((x^y).bit_count()==6 for x,y in combinations(A,2))
M=2047;W=[((a^(M if h&1 else 0)^(h>>1)) | ((a^(M if h in (1,2) else 0))<<11) | ([0,3,5,6][h]<<22)) for h in range(4) for a in A]
check(W)
for x in W:test([w for w in W if x!=w],(22,23,24))
check([0,4194303,25166847,25230351,29294607,25631857,28893297,28843905,25682817,21572790])
check([0,(1<<22)-1,((1<<11)-1)|(1<<22),(((1<<11)-1)<<11)|(1<<22),sum(1<<i for i in range(0,22,2))|(1<<23)])
assert C['full52']==3 and C['open'] and C['full48'] and C['near47']>=48
print('PASS',dict(C))