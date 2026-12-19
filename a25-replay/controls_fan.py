"""Integer checks on the valid control and actual nonvacuous double and triple stars."""
import json
from itertools import combinations
from pathlib import Path

def check(R):
    m=len(R);n=range(m);j=range(25)
    d=[[(a^b).bit_count() for b in R] for a in R]
    assert all(12<=d[a][b] and d[a][b]%2==0 for a,b in combinations(n,2))
    X=[[1-2*(a>>k&1) for k in j] for a in R]
    s=list(map(sum,zip(*X)));A=sum(v*v for v in s)
    H=[sum(v*w for v,w in zip(x,s)) for x in X]
    T=[[sum(x[a]*x[b] for x in X)-m*(a==b) for b in j] for a in j]
    B=sum(sum(v*v for v in t) for t in T)//2;V=sum(h*h for h in H)
    for r in [-3,0,1,2,3,40,54]:
        assert (2*r*m-r*r-2*B)*A<=2*r*V
        assert sum((r*T[a][b]+s[a]*s[b])**2 for a in j for b in j)==2*r*r*B+2*r*(V-m*A)+A*A
    if m%4==2:
        for r in [1,3]:assert 1152+4*A<=2*r*r*B+2*r*(V-m*A)+A*A
        assert 1914+4*A<=10*B+4*(V-m*A)+A*A
    b=[row.count(14) for row in d];assert 4*sum(v*v for v in b)<=sum(b)*(sum(b)+2)
    count=0;tails=0
    for a in n:
        near={k for k in n if d[a][k]==18};C={k for k in n if d[a][k]==16}
        if len(near)!=5:continue
        for k in near:
            L={v for v in n if d[k][v]==18 and v!=a}
            if len(L)!=4:continue
            U=near-{k};count+=1
            bridge=[3*x+3*y+sum(X[u][p] for u in U|L) for p,(x,y) in enumerate(zip(X[a],X[k]))]
            transfer=sum(25-2*d[u][v] for u in U for v in L)
            assert sum(x*x for x in bridge)<=2*transfer-4<=28
            assert all(transfer+sum(x*y for x,y in zip(row,bridge))>=2 for row in X)
            assert all(d[u][v]<=16 for u in U for v in L)
            if C:assert transfer>=12 and all(d[k][c]==12 for c in C)
            if len(C)==3:
                assert all(d[u][v]==12 for u in U|C for v in L);tails+=1
    print('PASS m',m,'A B H2',A,B,V,'saturated oriented edges',count,'clean fans tested at edges',tails)
    return count,tails
ctrl=[int(v,2) for v in Path('control-52.txt').read_text().split()];assert len(ctrl)==52
for p in (0,12,24):check([v^((v.bit_count()%2)<<p) for v in ctrl])
for k in [6,14,22,30,38,46]: check([v^((v.bit_count()%2)<<24) for v in ctrl[:k]])
pair=json.loads(Path('double-star.json').read_text())
assert check(pair)==(2,0)
assert check(pair+[20752254,12473085,8231355,20924994,12401796,8316161])==(2,2)
t=json.loads(Path('triple21.json').read_text());assert len(t)==21 and check(t)[1]>=3
