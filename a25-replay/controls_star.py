"""Independent checks of the modular cuts and projection on actual binary words."""
from itertools import combinations
from pathlib import Path
import json

def check(words):
    m=len(words); n=range(m); j=range(25)
    assert len(set(words))==m and all(0<=w<2**25 for w in words)
    D=[[(a^b).bit_count() for b in words] for a in words]
    assert all(12<=D[a][b]<=24 and not D[a][b]%2 for a,b in combinations(n,2))
    X=[[1-2*(w>>a&1) for a in j] for w in words]
    G=[[25-2*d for d in row] for row in D];H=list(map(sum,G));s=list(map(sum,zip(*X)))
    T=[[sum(x[a]*x[b] for x in X)-m*(a==b) for b in j] for a in j]
    dot=lambda a,b:sum(u*v for u,v in zip(a,b))
    A=dot(s,s); B=sum(dot(r,r) for r in T)//2;V=dot(H,H)
    E=[[2*T[a][b]+s[a]*s[b] for b in j] for a in j];cap=sum(dot(r,r) for r in E)
    assert cap==8*B+4*(V-m*A)+A*A
    if m%2==0:assert all(e%4==0 for row in E for e in row)
    ex=[[dot(a,b)-m*g for b,g in zip(G,a)] for a in G]
    J=[[2*ex[a][b]+H[a]*H[b] for b in n] for a in n]
    Z=[[dot(u,v) for u in E] for v in X]
    for i in n:
        for k in n:
            assert J[i][k]==dot(X[i],Z[k])
            if m%2==0: assert 4*abs(J[i][k])<=cap
            if D[i][k]==18: assert ex[i][k]>=H[i]+H[k]+10*m-576
    b=[r.count(14) for r in D];near=[{v for v in n if r[v]==18} for r in D]
    vec=[dot(b,y) for y in zip(*X)]
    assert dot(vec,s)==dot(b,H)
    assert dot(vec,vec)<=sum(b)**2+16*dot(b,b)+4*sum(b)
    for r in (-7,0,3,6,8):assert 0<=r*r*A+2*r*dot(b,H)+sum(b)**2+16*dot(b,b)+4*sum(b)
    for i,k in combinations(n,2):
        if D[i][k]<20:continue
        U=[x+y for x,y in zip(X[i],X[k])]
        if m%4==2:
            K=sum(v%4==2 for v in s)
            assert 4*K+4*(H[i]+H[k])<=A+16*(25-D[i][k])
            assert 716+12*(H[i]+H[k])-48*(25-D[i][k])<=3*A+B
        if D[i][k]==20:
            d=len(near[i])+len(near[k]);c=D[i].count(16)+D[k].count(16)
            assert d<=6 and (d!=5 or c<=3) and (d!=6 or c==0)
            S=near[i]|near[k];T={v for v in n if D[i][v]==16 or D[k][v]==16}
            L=[6*U[a]+2*sum(X[v][a] for v in S)+sum(X[v][a] for v in T) for a in j]
            assert dot(L,L)<=720+4*(d*d+24*d)+(c*c+24*c)-240*d-72*c+4*d*c
            if not c%2:assert all(0<=dot(L,L)+2*dot(X[v],L) for v in (i,k))
            if d in (5,6):print('PASS D20, combined D18,D16:',d,c)
    sat=[i for i in n if len(near[i])==5];tr=0
    for i in n:
        h=b[i];r=sum(b)-2*h
        assert r>=0 and 4*dot(b,b)<=4*(h*h+h)+(r+10)*r
    for i in sat:
        L=near[i];z=[2*X[i][a]+sum(X[u][a] for u in L) for a in j]
        assert set(z)<={-1,1}
        val=sum(dot(r,z)*v for r,v in zip(E,z))
        assert val==4*J[i][i]+4*sum(J[i][k] for k in L)+sum(J[u][v] for u in L for v in L)
        if m%2==0:assert 4*abs(val)<=cap
        lb=4*J[i][i]+4*sum(2*(H[i]+H[v]+10*m-576)+H[i]*H[v] for v in L)+sum(J[v][v] for v in L)
        for u,v in combinations(L,2):
            assert D[u][v]==12 and ex[u][v]>=144-2*m+H[u]+H[v]
            lb+=2*(2*(144-2*m+H[u]+H[v])+H[u]*H[v])
        assert lb<=val
    for C in combinations(sat,3):
        if not all(D[u][v]==16 for u,v in combinations(C,2)): continue
        tr+=1
        (a,)=[k for k in j if len({X[i][k] for i in C})==1]
        w=[0]*m
        for i in C:
            w[i]+=6
            for v in near[i]:w[v]+=1
            (v,)=[u for u in near[i] if X[u][a]==X[i][a]];w[v]+=1
        assert sum(w)==36 and w.count(0)==m-18
        assert [dot(w,t) for t in zip(*X)]==[12*X[C[0]][a]*(k==a) for k in j]
        assert all(D[u][v]==12 for i,k in combinations(C,2) for u in near[i] for v in near[k])
        for i in n:
            if w[i]==0:assert sum((d-12)*v for v,d in zip(w,D[i])) in (12,24)
    print('PASS size',m,'pairs',m*m,'stars',len(sat),'triangles',tr,'20/22/24 pairs',*[sum(r.count(k) for r in D)//2 for k in (20,22,24)])
    return len(sat),tr
R=[int(v,2) for v in Path('control-52.txt').read_text().split()];assert len(R)==52
for p in (0,12,24):check([w^((w.bit_count()%2)<<p) for w in R])
for k in (6,14,22,30,38,46):check([w^((w.bit_count()%2)<<24) for w in R[:k]])
for d in (20,22,24):check([0,2**d-1])
W=json.loads(Path('double-star.json').read_text());assert check(W)[0]>=2
assert check(W+[20752254,12473085,8231355,20924994,12401796,8316161])[0]>=2
assert check(json.loads(Path('triple21.json').read_text()))[0]>=4
tri=json.loads(Path('triangle18.json').read_text())
assert check(tri)[1]>=1
for outside in (921103,3853098):assert check(tri+[outside])[1]>=1
check([0, 1048575, 33554180, 33546490, 33300473, 32531211, 32605237, 32376903, 30579850, 28455380])
check([0, 1048575, 33554180, 33546490, 33300473, 32531211, 32605237, 32643270])
