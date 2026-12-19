"""Check the sign projection and local contacts on actual smaller codes, not the 54-only bounds."""
from pathlib import Path
from itertools import combinations, product
from collections import Counter
import json
C=Counter(); J=range(25)
def check(W):
    assert all(0<=w<1<<25 for w in W) and len(W)==len(set(W))
    I=range(len(W));X=[[(-1)**(w>>a&1) for a in J] for w in W]
    s=[sum(z) for z in zip(*X)];H=[sum(a*b for a,b in zip(row,s)) for row in X]
    D=[[(u^v).bit_count() for v in W] for u in W]
    for i,j in combinations(I,2):
        assert D[i][j]==sum(a!=b for a,b in zip(X[i],X[j])) and 12<=D[i][j]<=24 and D[i][j]%2==0
    P=[[max(0,(a-12)//2) for a in row] for row in D]
    mates=[next((j for j in I if D[i][j]>=20),i) for i in I]
    w=[2 if i!=mates[i] else D[i].count(14) for i in I];m=sum(w)
    Z=[sum(w[i]*X[i][a] for i in I) for a in J]
    exact=sum((Z[a]-5*s[a])**2 for a in J)
    free=sum(w[i]*P[i][j]*w[j] for i in I for j in I if j!=mates[i]);assert free>=0
    gain=sum(10*w[i]*H[i]-24*w[i]**2+4*w[i]*P[i][j]*w[j]-52*w[i] for i,j in enumerate(mates))
    assert m*m-52*m+25*sum(x*x for x in s)-gain==4*free+exact
    b=[row.count(14) for row in D];d=[row.count(18) for row in D]
    score=[15-3*d[i]+b[i]-8*row.count(20)-15*row.count(22)-24*row.count(24) for i,row in enumerate(D)]
    f=[min(2,b[i]) if i==j else (1 if score[i]+score[j]<4 else 2) for i,j in enumerate(mates)]
    M=sum(f); raised=sum(x*y for x,y in zip(f,H)); L=[sum(f[i]*X[i][a] for i in I) for a in J]
    cone=sum(f[i]*P[i][j]*f[j] for i in I for j in I)
    tight=sum(f[i]*P[i][j]*f[j]+(2*f[i]-1)*b[i] for i,j in enumerate(mates))
    assert cone>=tight
    toll=10*raised-24*sum(x*x for x in f)+4*tight
    for r in (0,4,5,6):
        assert M*M+r*r*sum(x*x for x in s)+(10-2*r)*raised-toll==sum((L[a]-r*s[a])**2 for a in J)+4*(cone-tight)
        C['rays']+=1
    for i,j in combinations(I,2):
        if D[i][j]==14:
            assert min(f[i],f[j])>=1 and f[i]*f[j]>=f[i]+f[j]-1
            C['paidEdges']+=1
        if D[i][j]>=20:C['pairWeight'+str(f[i])]+=1
    C['residual']+=d.count(4); assert max(d)<=5
    tests=[set(I)]
    for i,j in enumerate(mates):
        if i<j:
            T=set(I)-{i,j};tests.append(T)
            assert sum(D[z][v]==14 for z in T for v in T)+2*(b[i]+b[j])==sum(b)
            C['erase']+=1
    for a,u in product(J,(1,-1)):
        B={i for i in I if X[i][a]==u};out=set(I)-B
        off={i:b[i]+sum(D[i][j]==14 for j in out) for i in B}
        assert sum(off.values())<=sum(b)
        for i in B:
            if sum(P[i][j] for j in B)==6:
                nt=sum(D[i][j] in (14,18) for j in out)
                assert 2*nt+(d[i]<=3)<=7+off[i]+(d[i]==4)
                C['midRow']+=1
        for T in tests:
            price=sum(sum(D[i][j]==14 for j in T)+sum(D[i][j]==14 for j in T-B)+(d[i]==4) for i in B&T)
            assert price<=sum(D[i][j]==14 for i in T for j in T)+d.count(4)
            C['cutBill']+=1
    for i,j in enumerate(mates):
        assert mates[j]==i
        T=[v for v in I if D[i][v]==18]
        if len(T)>=2:assert sum(all(X[i][a]==X[v][a] for v in T) for a in J)<=1
        if i==j:continue
        L=[a for a in J if X[i][a]==X[j][a]]
        R=sum(s[a]%4==2 for a in L);z=H[i]+H[j]
        if not len(W)%2:
            assert (z-4*R)%8==0;C['activeMod']+=1
        if max(map(abs,s))<=2 and not len(W)%2:
            assert 8*sum(X[i][a]*s[a]==2 for a in L)==4*R+z;C['oriented']+=1
        if D[i][j]==20:
            U=T+[v for v in I if D[j][v]==18];assert len(U)==len(set(U))<=6
            if len(U)==6:
                assert all(sum(X[v][a] for v in U)==-3*(X[i][a]+X[j][a]) for a in J)
                for v in I:
                    assert sum(P[v][k] for k in U)+3*(P[v][i]+P[v][j])==3+6*(v in U)+18*(v in (i,j))
                    if v not in U+[i,j]:assert any(D[v][t] in (14,18) for t in U+[i,j]);C['outsider']+=1
                C['hex']+=1
        C['far'+str(D[i][j])]+=1
    C['projected']+=1;C['full52']+=len(W)==52
    return X,D,P

def columns(n,cuts):
    return [sum(1<<a for a,v in enumerate(cuts) if i in v) for i in range(n)]

def support(W,w):
    X,D,P=check(W);m=sum(w);I=range(len(W))
    assert all(x[24]==1 for x in X) and all(sum(w[i]*X[i][a] for i in I)==0 for a in range(24))
    assert all(sum(w[j]*P[i][j] for j in I)==6*w[i] for i in I)
    assert all(2*(w[i]+w[j])<=m for i,j in combinations(I,2))
    if len(W)==6:
        assert 3*max(w)<m and (len(set(w))==1 or sum(6*x>m for x in w)>=2)
    C['support'+str(len(W))]+=1
W=[int(w,2) for w in Path('control-52.txt').read_text().split()];assert len(W)==len(set(W))==52 and min((a^b).bit_count() for a,b in combinations(W,2))==12
for a in (0,12,24):
    V=[v^((v.bit_count()%2)<<a) for v in W];check(V)
    for n in (6,18,30,42,50):check(V[:n])
for W in [[0, 1048575, 33554180, 33546490, 33300473, 32531211, 32605237, 32376903, 30579850, 28455380], [0, 1048575, 33554180, 33546490, 33300473, 32531211, 32605237, 32643270], [0, 1048575, 33554180, 33546490, 33300473, 32531211, 15756404, 24216500, 28417050, 30586017, 28706246, 24807501, 16584743, 31668951], [0, 4194303, 32151649, 31269059, 32686470, 32314124, 31106584, 32853040, 30109479, 30727759, 31669470, 30206460, 30626809, 31766451], [0, 4194303, 25166847, 25230351, 29294607, 25631857, 28893297, 28843905, 25682817, 21572790]]:
    for n in range(2,len(W)+1):check(W[:n])
support(columns(4,[(0,1)]*2+[(0,2)]*10+[(0,3)]*12),[1]*4)
support(columns(5,[(0,i) for i in range(1,5)]*6),[2,1,1,1,1])
support(columns(6,[(4,5)]*4+[(4,i,j) for i,j in combinations(range(4),2) for _ in range(4 if i+j==3 else 3)]),[1]*4+[2,2])
support([0,16777152,16515135,261688,14909895,1867775],[1]*6)
# All ten balanced partitions twice; orient the nine mixed ones for weights 7 and 13.
F=columns(6,[(0,1,2),(3,4,5)]+[(i,j,k) for i in range(3) for j,k in combinations(range(3,6),2)]*2)
B=[0,(1<<20)-1]+[v+(31<<20) for v in F];check(B)
for u in (2,3,4,5):
    for A in combinations(range(20),12-u):
        v=sum(1<<i for i in A)+(((1<<u)-1)<<20)
        if all((v^w).bit_count()>=12 for w in B):check(B+[v]);break
    if C['outsider']:break
assert C['outsider']>0
assert C['full52']==3 and all(C[k] for k in ('hex','activeMod','oriented','far20','far22','support4','support5','support6'))
# Small positive controls with a real opposite 18-neighbor for each kind of bank.
for W,p in [([0, 16777152, 16515135, 261688, 14909895, 1867775, 31191486], [1, 1, 1, 1, 1, 1]), ([0, 16773120, 16519104, 262080, 14913535, 14708799, 1867320, 2064839, 31418876], [1, 1, 1, 1, 2, 2, 2, 2]), ([0, 11889365, 14267238, 7133619, 1981560, 11228845, 13078302, 7529931, 33554304], [1, 1, 1, 1, 1, 1, 1, 1])]:
    X,D,P=check(W);h=len(p);F=range(h)
    assert X[h][24]==-1 and all(X[i][24]==1 for i in F)
    assert all(sum(p[i]*X[i][a] for i in F)==0 for a in range(24))
    assert all(sum(p[j]*P[i][j] for j in F)==6*p[i] for i in F)
    assert 2*sum(p[j]*P[h][j] for j in F)==sum(p) and D[h][0]==18
    if h==6:
        assert sum(D[h][i] in (14,18) for i in F)==1;C['sixOpp']+=1
    elif max(p)==2:
        assert all(D[h][i]!=18 for i in range(1,4)) and any(D[h][i]==14 for i in range(4));C['halfOpp']+=1
    else:
        assert sum(D[h][i]==18 for i in F)==1 and any(D[h][i]==14 for i in F);C['fourOpp']+=1
check(json.loads(Path('double-star.json').read_text())[:5])
check(json.loads(Path('double-star.json').read_text()))
check([0,(1<<24)-1,((1<<13)-1)|(1<<24)])
assert all(C[t] for t in ('erase','rays','cutBill','residual','paidEdges','midRow','sixOpp','halfOpp','fourOpp'))
print('PASS',dict(C))