"""Check the pulse identities independently from the signs, without using M=54."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import json
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def norm(x):return dot(x,x)
C=Counter()
def check(W):
    I=range(len(W));J=range(25);assert all(0<=w<2**25 for w in W)
    X=[[1-2*int(a) for a in format(w,'025b')] for w in W]
    D=[[sum(a!=b for a,b in zip(x,y)) for y in X] for x in X]
    assert all(D[i][j]==(W[i]^W[j]).bit_count() and 12<=D[i][j]<=24 and not D[i][j]%2 for i,j in combinations(I,2))
    P=[[max(0,(d-12)//2) for d in row] for row in D]
    s=list(map(sum,zip(*X)));T=[[sum(row[a]*row[b] for row in X)-52*(a==b) for b in J] for a in J]
    for i,r in enumerate(X):
        l=sum(P[i]);p=15+2*l-norm(P[i]);q=sum(P[i][j]*P[i][k]*P[j][k] for j in I for k in I)
        w=[7*r[a]+sum(P[i][j]*X[j][a] for j in I) for a in J]
        assert [4*t for t in w]==[s[a]-dot(T[a],r) for a in J] and all((t-7-l)%2==0 for t in w)
        assert dot(w,r)==115-7*l+4*p and norm(w)==l*l-50*l+745+32*p-4*q
        if D[i].count(18)==5 and max(D[i])==18 and 14 not in D[i]:
            c=D[i].count(16);assert p==0 and q%4==0 and (c>1 or q%12==0)
            star=[2*r[a]+sum(X[j][a] for j in I if D[i][j]==18) for a in J]
            assert set(star)<={-1,1} and dot(star,r)==-5
            assert all((-4*w[a]-8*c)%16==4*(1-r[a]*star[a]) for a in J)
            C['clean'+str(c)]+=1
        C['rows']+=1
    C['codes']+=1
    if len(W)==52:C['full52']+=1
R=[int(w,2) for w in Path('control-52.txt').read_text().split()];assert len(R)==52
for site in (0,12,24):
    W=[v^((v.bit_count()%2)<<site) for v in R]
    for k in (6,14,22,30,38,46,52):check(W[:k])
for f in ('double-star','triangle18','triple21'):
    W=json.loads(Path(f+'.json').read_text());check(W)
    F=[v for v in W if (v^W[0]).bit_count()==18];T=[v for v in W if (v^W[0]).bit_count()==16]
    for c in range(len(T)+1):check([W[0]]+F+T[:c])
assert C['full52']==3 and all(C['clean'+str(c)] for c in range(4))
print('PASS',dict(C))