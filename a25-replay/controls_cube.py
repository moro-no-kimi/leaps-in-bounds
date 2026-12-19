"""Independent finite controls: no solver outputs and no inferred upper bounds."""
from itertools import combinations,product
from pathlib import Path
import json

def tr(M):
    return sum(a[i]*M[i][k]*M[k][j] for j,a in enumerate(M) for i in range(len(M)) if a[i] for k in range(len(M)))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def check(W):
    m=len(W);I=range(m);J=range(25)
    X=[[1-2*(w>>a&1) for a in J] for w in W]
    G=[[dot(x,y) for y in X] for x in X]
    D=[[(w^z).bit_count() for w in W] for z in W]
    assert len(set(W))==m and all(0<=v<2**25 for v in W)
    assert all(D[i][j]>=12 and D[i][j]%2==0 and G[i][j]==25-2*D[i][j] for i,j in combinations(I,2))
    P=[[(d-12)//2 if d else 0 for d in r] for r in D]
    s=list(map(sum,zip(*X))); T=[[sum(x[a]*x[b] for x in X) for b in J] for a in J]
    R=[[v-m*(a==b) for a,v in enumerate(r)] for b,r in enumerate(T)]
    H=list(map(sum,G));V=dot(H,H);A=dot(s,s);B=sum(R[i][j]**2 for i,j in combinations(J,2))
    assert tr(T)==tr(G) and sum(H)==A and sum(dot(r,r) for r in G)==25*m*m+2*B
    rhs=3*V-3*m*A+m**3+72*(25*m*m+2*B-2*A+m*m)-3*576*24*m+24**3*m-25*m**3-6*m*B
    assert tr(R)+64*tr(P)==rhs
    if m%4==2:
        k=sum(v%4==2 for v in s);missing=B-(4*k*k-100*k+1200)
        assert 0<=missing and A>=4*k and (A-4*k)%16==0
        assert V>=m*A+2*A-A*A//2-missing
        if missing<=56:
            assert 8*(tr(R)+12*B+200)<=64*(k**3+(25-k)**3)+6*missing*(4*max(k,25-k)+missing-24)
    L=[{j for j,d in enumerate(r) if d==14} for r in D]; b=list(map(len,L)); N=sum(b);Q=dot(b,b)
    C=[{j for j,d in enumerate(r) if d==16} for r in D]; c=list(map(len,C))
    F=[{j for j,d in enumerate(r) if d==18} for r in D]; sat={i for i in I if len(F[i])==5}
    for t in (4,5,6):
        slack=sum((t-b[i])*(t-b[j]) for i in I for j in L[i]);peaks=b.count(t)
        assert t*(t-1)*peaks<=Q-N
        for r in (1,2):
            if all(d==t or d<=t-r for d in b):assert r*r*(N-2*t*peaks)<=slack
        assert 4*slack+(8*t-24)*Q<=36*A+12*dot(b,H)+N*N+4*t*t*N
        if max(c)<=2 and all(b[i]<=t+2*(2-c[i]) for i in I):assert slack>=-4*t*sum(h*(2-v) for h,v in zip(b,c))
    for i in I:
        w=sum(P[j][k] for j in L[i] for k in L[i])
        for r in (0,1,2):assert 4*w+25*((r+b[i])%2)<=b[i]**2+24*b[i]-6*r*b[i]+25*r*r
    tri=bright=0
    for centers in combinations(sat,3):
        if any(D[i][j]!=16 for i,j in combinations(centers,2)):continue
        tri+=1;S=set.union(*(F[i] for i in centers));assert len(S)==15
        a,=[a for a in J if len({X[i][a] for i in centers})==1];sig=X[centers[0]][a]
        assert all(D[i][j]==12 for i,j in combinations(S,2))
        for i in centers:
            y=[sum(X[u][t] for u in F[i]) for t in J];assert y[a]==-3*sig
            p=[2*X[i][t]+sum(X[j][t] for j in centers)+y[t] for t in J]
            assert dot(p,p)<=12 and all(abs(dot(row,p))<=6 for row in X)
            for v in I:
                assert 2*(D[v][i]-12)+sum(D[v][j]-12 for j in centers)+sum(D[v][u]-12 for u in F[i])>=2
        for v in set(I)-S-set(centers):
            if X[v][a]!=sig:continue
            assert len(F[v]&S)<=len(L[v]&S)
            bright+=len(F[v]&S)
        assert N+4*(5*m-sum(map(len,F)))>=48
    print('PASS cube, projection, wedge, pivot, crossings',m,'triangles',tri,'bright 18 incidences',bright)
    return bright
raw=[int(w,2) for w in Path('control-52.txt').read_text().split()];assert len(raw)==52
for bit in (0,12,24):
    normalized=[w^((w.bit_count()&1)<<bit) for w in raw]
    check(normalized)
for m in (6,14,22,30,38,46):check(normalized[:m])
for name in ('double-star','triple21','triangle18'):check(json.loads(Path(name+'.json').read_text()))
tri=json.loads(Path('triangle18.json').read_text())
assert check(tri+[21635016])>0
for z in (921103,3853098):check(tri+[z])
# Arbitrary sign/residue triples: exhaust local inequalities including repeats.
count=0
for a,b,c in product((0,1),repeat=3):
    def sizes(x,y):return (-6,-2,2,6) if x==y else (-4,0,4)
    for u,v,w in product(sizes(a,b),sizes(b,c),sizes(c,a)):
        e,f,h=u*u-4*(a==b),v*v-4*(b==c),w*w-4*(c==a)
        assert 8*u*v*w<=(64+4*(e+f+h))*(a==b==c)+e*f+f*h+h*e
        if e+f+h==0:
            for i,j in product((-2*a,2*a),(-2*c,2*c)):
                assert 22*u*v*w+3*u*i*v*j<=176*(a==b==c)+6*b*w*j*i
        if w==2 and c==a and u==v:
            assert 8*u*v*w==(64+4*(e+f+h))*(a==b==c)+e*f+e*(16-8*(a==b)-e)
        count+=1
print('PASS residue triple controls',count)
assert all(3*V-3*54*A+54**3+72*(25*54**2+2*B-2*A+54**2)-3*576*24*54+24**3*54-25*54**3-6*54*B==186624-306*A-180*B+3*V for A,B,V in product((0,1),repeat=3))
