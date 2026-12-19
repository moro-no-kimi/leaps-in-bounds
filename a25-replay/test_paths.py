"""Independent integer checks on actual words. No claim that any control is optimal."""
from itertools import combinations
from pathlib import Path

mask=(1<<25)-1

def check(rows):
    m=len(rows)
    d=[[(x^y).bit_count() for y in rows] for x in rows]
    assert all(d[i][j]>=12 and d[i][j]%2==0 for i,j in combinations(range(m),2))
    X=[[1-2*(v>>a&1) for a in range(25)] for v in rows]
    G=[[sum(a*b for a,b in zip(u,v)) for v in X] for u in X]
    H=list(map(sum,G)); A=sum(H); B=(sum(v*v for r in G for v in r)-25*m*m)//2
    S=sum(15-3*r.count(18)+r.count(14)-8*r.count(20)-15*r.count(22)-24*r.count(24) for r in d)
    assert 8*S+3*A+B==m*(504-9*m)
    np=0
    for i,r in enumerate(d):
        t=[j for j,u in enumerate(r) if u==18];n=len(t)
        assert n<=5 and sum(v>=20 for v in r)<=1
        for j in range(m):
            u=r[j]; D=n+d[j].count(18); C=r.count(16)+d[j].count(16)
            if u==20: assert D<=6 and (D<6 or C==0) and (D<5 or C<=4)
            if u==22: assert C<=12 and m-50<=r.count(14)+d[j].count(14)
            if u>=20: assert all(not (r[k]>=16 and d[j][k]>=16) for k in range(m))
        Y=[sum(X[j][a] for j in t) for a in range(25)]
        if n==5: assert all(y*x in (-1,-3) for x,y in zip(X[i],Y))
        assert all(abs(Y[a]*Y[b]-n*X[i][a]*X[i][b])<=4+[0,0,2,8,16,0][n] for a in range(25) for b in range(25))
        for j,k in combinations(t,2):
            np+=2
            assert sum(a*b for a,b in zip(G[j],G[k]))-56*G[j][k]>=88-m+H[j]+H[k]
    print('PASS',m,'rows',np,'ordered paths, A B S',A,B,S)
    return np
rows=[int(v,2) for v in Path('control-52.txt').read_text().split()]
assert len(rows)==52
for a in [24,0,12]:
    v=[r^((r.bit_count()%2)<<a) for r in rows]
    check(v)
# A saturated distance-18 star: K5 edges and three private points per arm.
cells=list(combinations(range(5),2))+[(i,) for i in range(5) for _ in range(3)]
star=[0]+[mask^sum(1<<j for j,t in enumerate(cells) if i in t) for i in range(5)]
assert check(star)==20
for n in [20,22]: check([0,(1<<n)-1])
