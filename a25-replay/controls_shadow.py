"""Check sign and weighted identities on genuine subconfigurations. Maximality is used only in Lean."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
C=Counter()
def check(W):
    I=range(len(W));J=range(25);assert all(0<=w<2**25 for w in W)
    X=[[1-2*int(b) for b in format(w,'025b')] for w in W]
    D=[[sum(a!=b for a,b in zip(x,y)) for y in X] for x in X]
    assert all(12<=D[v][w]==(W[v]^W[w]).bit_count() and D[v][w]%2==0 for v,w in combinations(I,2))
    C['codes']+=1
    if len(W)==52:C['full52']+=1
    F=[{k for k in I if D[i][k]==18} for i in I]
    outs=[]
    for i in I:
        T={k for k in I if D[i][k]==16}
        if len(F[i])!=5 or len(T)!=3:continue
        for j in F[i]:
            if len(F[j])!=5:continue
            U=F[j]-{i}
            coeff=[6*(v==i)+2*(v==j)+2*(v in F[i])+(v in T)+(v in U) for v in I]
            assert sum(coeff)==25 and sum(bool(b) for b in coeff)==13
            z=[sum(coeff[v]*X[v][a] for v in I) for a in J]
            assert set(z)<={1,-1};C['shadows']+=1
            B=set()
            for v in I:
                dist=sum(a!=b for a,b in zip(z,X[v]))
                cost=sum(coeff[k]*max(0,D[k][v]-12)//2 for k in I)
                assert dist==2*cost-12*coeff[v]
                if coeff[v]:assert dist==12
                if dist<12:
                    assert cost<=5 and D[i][v]==12 and D[j][v]<=14 and all(D[k][v]<=16 for k in F[i])
                    B.add(v);C['blocked']+=1
                C['dots']+=1
            if i==0:outs.append((int(''.join('1' if b<0 else '0' for b in z),2),B))
    return outs
R=[int(w,2) for w in Path('control-52.txt').read_text().split()];assert len(R)==52
for site in (0,12,24):check([v^((v.bit_count()%2)<<site) for v in R])
for f in ('double-star','triangle18','triple21'):check(json.loads(Path(f+'.json').read_text()))
# One added real word simultaneously blocks three distinct shadows, not three separate blockers.
W=[0, 33547248, 33496974, 33095277, 29883739, 4193463, 17488894, 10893309, 5844987, 1461839, 5673875, 6752630, 8494887, 11223451, 13718364, 17131414, 18954447, 21763135, 29641641, 30024519, 31491802]
Z=check(W);assert sorted(z for z,B in Z)==[6979344,13270672,17776224]
V=7240216
assert sorted((V^z).bit_count() for z,B in Z)==[4,6,10]
for mask in (0,0x1f04131):
    Z=check([w^mask for w in W+[V]])
    assert len(set(z for z,B in Z))==3 and all(21 in B for z,B in Z)
assert C['full52']==3 and C['blocked']>=6
print('PASS',dict(C),'joint blocker distances 4,6,10 on 22 rows, not a 54-word witness')
