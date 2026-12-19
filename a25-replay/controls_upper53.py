"""Independent integer checks for projection, odd splits, corner and payment identities.
No 54-word impossibility is assumed here. Size-specific branches only fire when
all scalar hypotheses needed by the tested algebra hold on the actual input.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
C=Counter()
J=range(25)
def test(W,corner=False):
    I=range(len(W));m=len(W)
    assert len(set(W))==m and all(0<=v<2**25 and v.bit_count()%2==0 for v in W)
    X=[[1-2*(v>>a&1) for a in J] for v in W]
    D=[[(v^w).bit_count() for w in W] for v in W]
    assert all(D[i][j]==sum(x!=y for x,y in zip(X[i],X[j]))>=12 for i,j in combinations(I,2))
    C['cases']+=1;C['full52']+=m==52
    s=list(map(sum,zip(*X)));k=sum(abs(v)==2 for v in s)
    G=[[sum(row[a]*row[b] for row in X) for b in J] for a in J]
    grid=m%4==2 and max(map(abs,s))<=2 and all(abs(G[a][b])==2*((s[a]==0)==(s[b]==0)) for a,b in combinations(J,2))
    def vec(A,a):return [sum(X[i][b] for i in A) for b in J if a!=b]
    def sq(v):return sum(z*z for z in v)
    for a in J:
        for u in (-1,1):
            T={i for i in I if X[i][a]==u}
            v=vec(T,a);q=sq(v)
            assert all(2*sum(X[i][b] for i in T)==s[b]+u*G[a][b] for b in J)
            assert 2*len(T)==m+u*s[a];C['projections']+=1
            if m==52:C['full52projections']+=1
            tight=grid and u*s[a]==2 and k<=11
            if tight:
                assert len(T)%2==0 and q<=4*(k-1)<48;C['sharpGrid']+=1
            # Each component separated by a wall of 12s has an orthogonal complement.
            left=T.copy()
            while left:
                K={left.pop()};front=K.copy()
                while front:
                    i=front.pop();nei={j for j in left if D[i][j]>12}
                    left-=nei;K|=nei;front|=nei
                R=T-K;f=vec(K,a);g=vec(R,a)
                assert all(D[i][j]==12 for i in K for j in R)
                assert sum(z*w for z,w in zip(f,g))==0 and sq(f)+sq(g)==q
                if R:C['properWalls']+=1
                if len(K)%2:
                    assert sq(f)>=24;C['odd']+=1
                    if len(T)%2==0:
                        assert sq(g)>=24 and q>=48 and not tight;C['oddSplits']+=1
                if tight:assert len(K)%2==0
    if corner:
        assert all(X[i][24]==1 for i in range(8)) and all(sum((1+(i>=4))*X[i][a] for i in range(8))==0 for a in range(24))
        if sq(vec(range(8),24)) and any(D[i][j]>=20 for i,j in combinations(range(4),2)):
            for i in range(4):
                assert any(D[i][j]>=20 for j in range(4)) and any(D[i][j]==14 for j in range(4,8));C['mirrorMark']+=1
    if any(24 in r for r in D):return
    b,c,d,t,l=([r.count(h) for r in D] for h in (14,16,18,20,22))
    M=[next((j for j in I if D[i][j]>=20),i) for i in I]
    assert max(d)<=5 and all(t[i]+l[i]<=1 and M[M[i]]==i for i in I)
    for i in I:
        if M[i]!=i:continue
        A=[a for a in J if X[i][a]*s[a]==2]
        Y=[sum(X[j][a] for j in I if D[i][j]==18) for a in A]
        mint=sum(2*b[i]+8*(y==d[i]*X[i][a])+2*(d[i]==4 and c[i]>=3 and y==-4*X[i][a]) for a,y in zip(A,Y))
        prize=[8*k,56,8,8,8,0][d[i]]
        assert mint<=len(A)*2*b[i]+prize;C['cashBonus']+=1;C['saturatedSolo']+=d[i]==5
    if any(t[i] and d[i]+d[M[i]]>5 or M[i]!=i and d[i]>=4 or l[i] and d[i] for i in I):
        C['outsidePairHyp']+=1;return
    S=sum(10-d[i]-d[j]-5*t[i]-10*l[i] for i,j in enumerate(M))
    U=sum(5-d[i] for i in I if M[i]==i and d[i]<=3);R=d.count(4)
    Z=sum(t[i] for i in I if not d[i]);L=sum(t[i] for i,j in enumerate(M) if d[i]+d[j]==5)
    fresh=sum(5-d[i] for i in I if M[i]==i and 5-d[i]<=3)
    assert 2*(U+R)+sum(t)+2*Z<=S+L and 2*(U+R)+L+6*Z<=S+sum(t)
    assert Z+L<=sum(t);C['zen']+=1
    if S<=6:assert fresh==U+R;C['smallSlack']+=1
    if U<4:assert R<=fresh and S<=2*fresh+5*(sum(t)-L);C['fresh']+=1
    for a in J:
        for u in (-1,1):
            T={i for i in I if X[i][a]==u}
            cost=sum(b[i]+sum(D[i][j]==14 for j in set(I)-T)+(2 if M[i]!=i and M[i] in T else 4*(d[i]!=5)) for i in T)
            assert cost<=sum(b)+4*R+2*U+2*sum(t)+2*sum(l)
            assert cost+4*Z+2*U<=sum(b)+2*S+2*L+2*sum(l);C['blueSlim']+=1
W=Path('control-52.txt').read_text().split()
assert len(W)==len(set(W))==52 and all(len(w)==25 and not set(w)-set('01') for w in W)
H=Counter(sum(a!=b for a,b in zip(w,v)) for w,v in combinations(W,2))
assert H==Counter((int(w,2)^int(v,2)).bit_count() for w,v in combinations(W,2)) and sum(H.values())==1326 and min(H)==12
for a in (0,12,24):
    Q=[int(w,2)^((w.count('1')%2)<<a) for w in W]
    for n in (6,14,28,38,50,52):test(Q[:n])
    U=[]
    for v in Q:
        if all((v^w).bit_count()!=24 for w in U):U.append(v)
    test(U)
for h in (12,14,16,18,20,22):test([0,2**h-1])
for f in ('triple21','triangle18','double-star'):test(json.loads(Path(f+'.json').read_text()))
cells=list(combinations(range(5),2))+[(i,) for i in range(5) for _ in range(3)]
test([0]+[(2**25-1)^sum(1<<j for j,t in enumerate(cells) if i in t) for i in range(5)])
corner9=[0,16773120,16519104,262080,14913535,14708799,1867320,2064839,31418876];test(corner9,True)
test([0,16777200,16760844,16380,15744523,1048071,16253434,508405],True)
for Q in [[0,1048575,33554180,33546490,33300473,32531211,32605237,32643270],[0,4194303,32151649,31269059,32686470,32314124,31106584,32853040,30109479,30727759,31669470,30206460,30626809,31766451]]:
    for n in range(2,len(Q)+1):test(Q[:n])
    for i in range(2,len(Q)):test(Q[:i]+Q[i+1:])
assert C['full52']==3 and C['full52projections']==150
assert all(C[n]>0 for n in ('properWalls','oddSplits','sharpGrid','cashBonus','saturatedSolo','mirrorMark','zen','smallSlack','fresh','blueSlim'))
print('PASS raw minimum',min(H),'pairs',sum(H.values()),'histogram',dict(sorted(H.items())))
print('PASS majority projections, odd walls, corner marks and payments',dict(C))