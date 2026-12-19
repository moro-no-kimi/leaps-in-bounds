"""Regression of size-independent paired incidence, price, and sign formulas only."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import random
rng=random.Random(251254)
J=range(25); C=Counter();allbits=2**25-1
def test(W):
    I=range(len(W));assert len(W)==len(set(W)) and all(0<=w<=allbits and w.bit_count()%2==0 for w in W)
    X=[[1-2*(w>>a&1) for a in J] for w in W];s=list(map(sum,zip(*X)))
    H=[sum(p*q for p,q in zip(row,s)) for row in X]
    D=[[sum(x!=y for x,y in zip(r,t)) for t in X] for r in X]
    assert all(12<=D[i][j]==(W[i]^W[j]).bit_count()<=24 for i,j in combinations(I,2))
    d=[r.count(18) for r in D];b=[r.count(14) for r in D]
    assert max(d)<=5
    A={a for a in J if abs(s[a])==2};K=len(A)
    C['inputs']+=1;C['norm52']+=len(W)==52
    for a in J:
        for u in (1,-1):
            B={v for v in I if X[v][a]==u};O=set(I)-B
            total=0
            for i in B:
                pay=b[i]+sum(D[i][j]==14 for j in O)+(d[i]==4);net=max(0,pay-(d[i]<=3));total+=net
                if d[i]<=3 and b[i]:assert net<pay;C['strict']+=1
                if sum(max(0,D[i][j]-12) for j in B)==12:
                    assert 2*sum(D[i][j] in (14,18) for j in O)<=7+net;C['rebate']+=1
            assert total<=sum(b)+d.count(4)
    pairs=[]
    for i,j in combinations(I,2):
        L={a for a in J if X[i][a]==X[j][a]}
        if max(map(abs,s))<=2:
            z=sum(X[i][a]*s[a]==X[j][a]*s[a]==2 for a in J)
            assert 8*z==4*len(A&L)+H[i]+H[j]<=4*(25-D[i][j])+H[i]+H[j];C['share']+=1
            if D[i][j]==20:C['farShare']+=1
        if D[i][j]==20:pairs.append((i,j,L))
    for (i,j,L),(k,l,M) in combinations(pairs,2):
        U={i,j,k,l};assert len(U)==4;C['duos']+=1
        T=set(I)-U;V=sum(5-d[v] for v in T);R=d.count(4)
        assert R<=V and 2*sum(t<5 for t in d)<=8+V+R
        assert 2*len(L&{a for a in J if X[i][a]==X[k][a]})==30-D[i][k]-D[j][k]<=6
        bp=lambda x,y: 2 if d[x]+d[y]==0 else int(d[x]+d[y]<=3)
        Y=0;needed=0
        for a in A:
            B={v for v in I if X[v][a]*s[a]==2};O=set(I)-B
            shut={v for v in B if all(D[v][t]<18 for t in O)}
            y=sum(all(D[v][t]!=18 or X[v][a]==X[t][a] for t in I) for v in T)
            assert len(shut)<=y+bp(i,j)*(a in L)+bp(k,l)*(a in M)
            if U<=B:assert a in L&M
            C['covered']+=int(U<=B);C['cells']+=1;C['shutEnds']+=len(shut&U);Y+=y;needed+=len(shut)
        assert needed<=Y+5*(bp(i,j)+bp(k,l))
        if K>=5:
            assert (V-R>3 or Y<=V) and (V-R>4 or 4*(Y-R)<=7*(V-R));C['store']+=1
W=[int(t,2) for t in Path('control-52.txt').read_text().split()]
assert len(W)==len(set(W))==52 and min((p^q).bit_count() for p,q in combinations(W,2))==12
for a in (0,12,24):
    A=[w^((w.bit_count()%2)<<a) for w in W];test(A);test(A[:50])
# Random extensions of two disjoint length-20 pairs, preserving even distances.
for run in range(20):
    W=[0,(1<<20)-1]
    for attempt in range(10000):
        v=rng.randrange(1<<25);z=v^allbits^sum(1<<a for a in rng.sample(list(J),5))
        if v.bit_count()%2==0 and all((t^w).bit_count()>=12 for t in (v,z) for w in W):W.extend([v,z]);break
    assert len(W)==4;test(W)
    for attempt in range(8000):
        v=rng.randrange(1<<25)
        if v.bit_count()%2==0 and all((v^w).bit_count()>=12 for w in W):
            W.append(v)
            if len(W)%2==0:test(W)
        if len(W)>=16:break
assert C['norm52']==3 and all(C[k] for k in ('share','farShare','strict','rebate','duos','cells','store','covered','shutEnds'))
print('PASS paired checks',dict(C))