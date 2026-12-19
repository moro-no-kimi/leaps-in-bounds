"""Direct vector and triangle tests; the 54-only pricing grid is separate."""
from itertools import combinations,product
from collections import Counter
from pathlib import Path
import json
C=Counter()
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def norm(x):return dot(x,x)
def pair(L,p,e,m0):
    t=(e-12)//2;r=m0-t
    return L*L+(4*r+48-16*m0)*L+(8*m0-24)*p+30*(24-8*m0)+96*r*t+r*r*(100-4*e)+8*t**3
def check(W):
    m=len(W);I=range(m);J=range(25)
    assert len(set(W))==m and all(0<=w<2**25 for w in W)
    X=[[1-2*int(b) for b in format(w,'025b')] for w in W]
    D=[[sum(a!=b for a,b in zip(u,v)) for v in X] for u in X]
    assert all(D[i][j]==(W[i]^W[j]).bit_count() and 12<=D[i][j]<=24 and not D[i][j]%2 for i,j in combinations(I,2))
    s=list(map(sum,zip(*X)));H=[dot(s,t) for t in X]
    P=[[max(0,(d-12)//2) for d in row] for row in D]
    l=list(map(sum,P));Z=list(map(norm,P))
    p=[15-3*u.count(18)+u.count(14)-8*u.count(20)-15*u.count(22)-24*u.count(24) for u in D]
    Y=[[dot(row,v) for v in zip(*X)] for row in P]
    P2=[[dot(u,v) for v in P] for u in P]
    Q=[dot(u,v) for u,v in zip(P,P2)]
    assert sum(Q)==6*sum(P[i][j]*P[j][k]*P[k][i] for i,j,k in combinations(I,3))
    C['codes']+=1;C['words']+=m
    if m==52:C['full52']+=1
    for i in I:
        assert H[i]==m+24-4*l[i] and Z[i]==2*l[i]+15-p[i]
        B=l[i]**2-64*l[i]+1000+40*p[i]-4*Q[i]
        assert B==norm([8*a+b for a,b in zip(X[i],Y[i])]) and B>=25*(l[i]%2) and Q[i]%2==0
        c=D[i].count(16)
        if max(D[i])==18 and D[i].count(18)==5 and 14 not in D[i]:
            assert Q[i]<=24*(3-c);C['solo_c'+str(c)]+=1
            if Q[i]>0:C['positive_clean']+=1
        for j in I:
            e=D[i][j]
            if i==j or e<20 and (j-i)%m!=1:continue
            C['pair'+str(e)]+=1
            t=P[i][j];L=l[i]+l[j];u=p[i]+p[j]
            cross=dot(P2[i],P[j]);rem=cross-t*(Z[i]+Z[j]-t*t)
            assert rem>=0
            if e==20 and D[i].count(18)+D[j].count(18)==4 and D[i].count(16)+D[j].count(16)==8:
                f=[2*int(18 in (D[i][v],D[j][v]))+int(16 in (D[i][v],D[j][v])) for v in I]
                fc=dot(f,[dot(row,f) for row in P]);assert fc<=2 and norm(f)==24 and sum(f)==16
                vec=[6*(X[i][a]+X[j][a])+dot(f,col) for a,col in enumerate(zip(*X))]
                assert norm(vec)+4*fc<=16 and norm([v+x for v,x in zip(vec,X[i])])>=25
                C['blend']+=1
                if 14 not in D[i]+D[j]:
                    assert Q[i]+Q[j]<=8;C['eightBlend']+=1
            for m0 in (10,11,13):
                r=m0-t;w=[r*(X[i][a]+X[j][a])+Y[i][a]+Y[j][a] for a in J]
                loss=pair(L,u,e,m0)-4*(Q[i]+Q[j])-norm(w)
                assert loss==8*rem+2*(8*r-24)*P2[i][j]>=0 and norm(w)>=25*(L%2)
                C['double_cone']+=1
R=[int(w,2) for w in Path('control-52.txt').read_text().split()];assert len(R)==52
for site in (0,12,24):
    words=[v^((v.bit_count()%2)<<site) for v in R]
    for k in (6,14,22,30,38,46,52):check(words[:k])
for f in ['triple21','triangle18','double-star']:check(json.loads(Path(f+'.json').read_text()))
for words in [[0, 1048575, 33554180, 33546490, 33300473, 32531211, 32605237, 32376903, 30579850, 28455380], [0, 1048575, 33554180, 33546490, 33300473, 32531211, 32605237, 32643270], [0, 1048575, 33554180, 33546490, 33300473, 32531211, 15756404, 24216500, 28417050, 30586017, 28706246, 24807501, 16584743, 31668951], [0, 4194303, 32151649, 31269059, 32686470, 32314124, 31106584, 32853040, 30109479, 30727759, 31669470, 30206460, 30626809, 31766451], [0, 4194303, 25166847, 25230351, 29294607, 25631857, 28893297, 28843905, 25682817, 21572790]]:
    check(words)
    for k in range(3,len(words)):check(words[:k])

for f in ('triple21','triangle18'):
    W=json.loads(Path(f+'.json').read_text()); tips=[v for v in W if (v^W[0]).bit_count()==18]
    assert len(tips)==5
    V=[v for v in W if (v^W[0]).bit_count()==16]
    for c in range(len(V)+1):check([W[0]]+tips+V[:c])
# 54-row high-score branch only: check aggregate pair tribute for every degree sum in the local envelope.
for e in (20,22,24):
    for d,c,b in product(range(7),range(27),range(49)):
        if e==20 and c>[26,26,26,13,8,3,0][d]:continue
        if e==22 and (d or c>12 or b<4):continue
        if e==24 and (d or c):continue
        L=e-12+3*d+2*c+b
        if not 34<=L<=48:continue
        p={20:14,22:0,24:-18}[e]+b-3*d;h=156-4*L
        if e==24 and 8*h>52+16*(100-4*e):continue
        trib=6*(h+12+36*p-16*(10-d))+21*p-38*(3*p-10+d)+44*(e==22)
        q4=min(pair(L,p,e,x) for x in (11,13))
        assert 4*(q4//8)<=trib,(e,d,c,b,L,p,h,q4,trib)
        if e==22 and b>=5:
            assert 4*(q4//8)+83<=trib and 5<=3*p-10
            C['new22']+=1
        C['grid'+str(e)]+=1
# Separate fee envelope. Check no code-specific power bound is extrapolated to other sizes.
for e in (20,22,24):
    for d,c,b in product(range(7),range(27),range(49)):
        if e==20 and c>[26,26,26,13,8,3,0][d]:continue
        if e==22 and (d or c>12 or b<5):continue
        if e==24 and (d or c or b<24):continue
        L=e-12+3*d+2*c+b
        if not 33<=L<=48:continue
        p={20:14,22:0,24:-18}[e]+b-3*d;h=156-4*L
        if p<2:continue
        qu=min(pair(L,p,e,m)//8*2 for m in (10,11,13))
        if d==4 and c==8 and b==0:qu=min(qu,8)
        fee=6*h+72+135*p-66*(10-d)
        assert 2*qu<=fee,(e,d,c,b,L,p,h,qu,fee)
        C['fee'+str(e)]+=1
assert all(C[n] for n in ('blend','eightBlend','fee20','fee22','fee24')),C
assert C['full52']==3 and all(C[key] for key in ['positive_clean','pair20','pair22','pair24','grid20','grid22','grid24','new22']+['solo_c'+str(c) for c in range(4)])
print('PASS',dict(C))