"""Independent local controls for HighPair4 .. FarResult4. No 54-row assumption on these words."""
from itertools import combinations,product
from collections import Counter
from pathlib import Path
import json
C=Counter()
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def norm(x):return dot(x,x)
def check(W):
    m=len(W);I=range(m);J=range(25)
    assert len(set(W))==m and all(0<=w<2**25 for w in W)
    X=[[1-2*int(b) for b in format(w,'025b')] for w in W]
    D=[[sum(a!=b for a,b in zip(u,v)) for v in X] for u in X]
    assert all(D[i][j]==(W[i]^W[j]).bit_count() and 12<=D[i][j]<=24 and not D[i][j]%2 for i,j in combinations(I,2))
    s=list(map(sum,zip(*X)));H=[dot(s,t) for t in X];A=norm(s);k=sum(v%4==2 for v in s)
    C['codes']+=1;C['words']+=m
    if m==52:C['full52']+=1
    for i in I:
        d,c,b=[D[i].count(r) for r in (18,16,14)]
        assert H[i]==m+24-4*sum((d-12)//2 for d in D[i] if d)
        assert d<=5 and (d<4 or c<=7) and (d<5 or c<=3)
        if d>=4:C['solo-high']+=1
        assert sum(r>=20 for r in D[i])<=1
        if m%4==2:assert 4*abs(H[i])<=A+4*k
        for j in I:
            e=D[i][j]
            if j!=i and e<20:continue
            F=[v for v in I if D[i][v]==18];T=[v for v in I if D[i][v]==16]
            for r,t,z in ([(2,1,1),(5,3,2),(6,3,2),(5,3,0),(7,6,0)] if e in (20,22) else [(5,0,2)]):
                for a,l in {(d,c),(d,0),(0,c),(d//2,c//2)}:
                    L=[r*X[i][o]+t*X[j][o]+z*sum(X[v][o] for v in F[:a])+sum(X[v][o] for v in T[:l]) for o in J]
                    assert 25*((r+t+z*a+l)%2)<=norm(L)<=25*(r*r+t*t)+2*(25-2*e)*r*t+z*z*a*(24+a)+l*(24+l)+2*z*a*l-22*r*z*a-14*r*l+2*t*(z*a+l)
                    C['biased']+=1
            if e<20:continue
            C['ordered'+str(e)]+=1
            U=[a+b for a,b in zip(X[i],X[j])];assert norm(U)==100-4*e
            O=[v for v in I if v!=i and v!=j]
            for a in (16,18):assert not any(D[i][v]==D[j][v]==a for v in O)
            V=[v for v in O if 18 in (D[i][v],D[j][v])];Y=[v for v in O if 16 in (D[i][v],D[j][v])]
            assert not set(V)&set(Y)
            a,l=len(V),len(Y)
            if e==20:
                assert d<=3 and (d==0 or c<=[99,10,6,3][d])
                assert a<=6 and l<=[54,54,54,13,8,3,0][a]
                Z=[3*U[o]+sum(X[v][o] for v in V) for o in J]
                L=[2*Z[o]+sum(X[v][o] for v in Y) for o in J]
                assert norm(Z)<=180+a*a-36*a
                assert norm(L)<=720+4*a*(24+a)+l*(24+l)-240*a-72*l+4*a*l
                if (a,l)==(4,8):
                    assert 3*d+c==10 and norm(L)<=16;C['fourBalance']+=1
                if (a,l)==(5,3):
                    assert norm(L)==25 and dot(L,U)<=2 and norm(Z)==25
                    if m%4==2:
                        assert 4*dot(L,s)<=A+4*k-4*(H[i]+H[j])+80+8*dot(L,U);C['offsetSign']+=1
                if a==6:assert not norm(Z);C['vanish6']+=1
            if e==22:
                assert not a and c<=8 and l<=12
                M=[v for v in O if 14 in (D[i][v],D[j][v])]
                K=[o for o in J if X[i][o]==X[j][o]];assert len(K)==3
                buckets=Counter(tuple(o for o in K if X[i][o]!=X[v][o]) for v in O if v not in M+Y)
                assert all(len(t)==1 and n<=12 for t,n in buckets.items()) and m<=2+len(M)+l+sum(buckets.values()) and m-50<=len(M)
                C['distinct14']+=len(M)
                if l==12:
                    assert c==6 and all(6*U[o]+sum(X[v][o] for v in Y)==0 for o in J);C['sixAt22']+=1
            if e==24:assert not (a or l)
R=[int(w,2) for w in Path('control-52.txt').read_text().split()];assert len(R)==52
for site in (0,12,24):
    words=[v^((v.bit_count()%2)<<site) for v in R]
    for k in (6,14,22,30,38,46,52):check(words[:k])
for f in ['triple21','triangle18','double-star']:check(json.loads(Path(f+'.json').read_text()))
for words in [[0, 1048575, 33554180, 33546490, 33300473, 32531211, 32605237, 32376903, 30579850, 28455380], [0, 1048575, 33554180, 33546490, 33300473, 32531211, 32605237, 32643270], [0, 1048575, 33554180, 33546490, 33300473, 32531211, 15756404, 24216500, 28417050, 30586017, 28706246, 24807501, 16584743, 31668951], [0, 4194303, 32151649, 31269059, 32686470, 32314124, 31106584, 32853040, 30109479, 30727759, 31669470, 30206460, 30626809, 31766451], [0, 4194303, 25166847, 25230351, 29294607, 25631857, 28893297, 28843905, 25682817, 21572790]]:
    check(words)
    for k in range(3,len(words)):check(words[:k])
# Exhaust the local integer rate checks for m=54, not putative codeword data.
for a,b in product(range(4),repeat=2):
    for c,d in product(range([14,11,7,4][a]),range([14,11,7,4][b])):
        if c+d>[26,26,26,13,8,3,0][a+b]:continue
        if (a+b,c+d)==(4,8) and 3*a+c!=10:continue
        for e in range(28-3*a-2*c):
            for f in range(28-3*b-2*d):
                p=14-3*(a+b)+e+f;D=10-a-b;h=62-4*(e+2*c+3*a);k=62-4*(f+2*d+3*b)
                if p<1 or h+k< -52:continue
                u=(1+(a>0))*max(0,-6-h)+(1+(b>0))*max(0,-6-k)
                assert 3*u<=40*p and 7*u+20*D<=100*p and u+32*D<=72*p+2*(h+k+12)
                C['rate20']+=1
assert C['full52']==3 and all(C[n]>0 for n in ['fourBalance','offsetSign','vanish6','sixAt22','distinct14','ordered24','solo-high','rate20'])
print('PASS',dict(C))
