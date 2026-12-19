"""Independent exact integer rank, exterior contact and oriented face tests."""
from pathlib import Path
from itertools import product,combinations
from math import gcd
from collections import Counter
import json
C=Counter()
J=range(25)
def relation(rows):
    n=len(rows); A=[r+[int(i==j) for j in range(n)] for i,r in enumerate(rows)]
    k=0
    for b in range(24):
        p=next((i for i in range(k,n) if A[i][b]),None)
        if p is None:continue
        A[p],A[k]=A[k],A[p];u=A[k]
        for i in range(k+1,n):
            v=A[i]
            if v[b]:
                r=[x*u[b]-y*v[b] for x,y in zip(v,u)];d=gcd(*r);A[i]=[x//d for x in r]
        k+=1
    if k==n:return None
    assert n==k+1 and not any(A[k][:24]);v=A[k][24:];assert min(v)>0 or max(v)<0
    return list(map(abs,v))
def check(W,flow=True):
    I=range(len(W));X=[[1-2*((w>>a)&1) for a in J] for w in W];assert all(0<=w<2**25 for w in W)
    D=[[(v^w).bit_count() for w in W] for v in W]
    assert all(D[i][j]==sum(x!=y for x,y in zip(X[i],X[j])) and 12<=D[i][j]<=24 and D[i][j]%2==0 for i,j in combinations(I,2))
    P=[[max(0,(d-12)//2) for d in r] for r in D]
    T=[[j for j in I if D[i][j]==18] for i in I];stars=[]
    for i,t in enumerate(T):
        d=len(t);blind=sum(all(X[j][a]==X[i][a] for j in t) for a in J);assert d<=5 and blind<=[25,7,3,2,1,0][d]
        if d==4:assert sum(all(X[j][a]!=X[i][a] for j in t) for a in J)<=3
        stars.append([2*X[i][a]+sum(X[j][a] for j in t) for a in J]);C['degree'+str(d)]+=1
        if d==5:assert set(stars[-1])<={1,-1}
        for j in I:
            if D[i][j]==24:
                assert all(D[i][k]+D[j][k]<=26 for k in I);C['24tax']+=sum(D[i][k]==14 for k in I)
            if D[i][j]==20:assert d<=3
            if D[i][j]>=22:assert d==0
    if flow:
        for a,b in combinations(J,2):
            for u,v in product((1,-1),repeat=2):
                p=[(1+u*r[a])*(1+v*r[b]) for r in X];q=[(1-u*r[a])*(1-v*r[b]) for r in X];total=0
                for i in I:
                    f=sum(p[j] for j in T[i]);h=sum(q[j] for j in T[i]);fee=p[i]*h-q[i]*f+20*q[i];assert fee>=0;total+=fee
                    assert f-h==2*(u*stars[i][a]+v*stars[i][b])-4*(u*X[i][a]+v*X[i][b])
                    if u*X[i][a]==v*X[i][b] and u*stars[i][a]==v*stars[i][b]==-1:assert fee>=48;C['pin']+=1
                assert total==20*sum(q);C['flows']+=1
    for a,u in product(J,(1,-1)):
        B={i for i in I if X[i][a]==u};out=set(I)-B;left=B.copy();count=0
        while left:
            L=[left.pop()]
            for i in L:
                t={j for j in left if P[i][j]};L+=sorted(t);left-=t
            v=relation([X[i][:a]+X[i][a+1:] for i in L]);C['components']+=1
            if v is None:continue
            count+=1;w=dict(zip(L,v));m=sum(v)
            assert all(sum(w[i]*X[i][b] for i in L)==0 for b in J if b!=a)
            for i in I:
                assert 4*sum(w[j]*P[i][j] for j in L)==24*w.get(i,0)+(1-u*X[i][a])*m
                if i in out and any(D[i][j]==18 for j in L):C['outer18']+=1
            if all(any(D[i][j]>=18 for j in out) for i in L):assert 6*max(v)<=m
            if 6*max(v)<=m:
                assert len(L)>=6 and len(L)!=7
                if len(L)==6:
                    assert max(v)==min(v) and all(sum(P[i][j] for j in L)==3 for i in out);C['six']+=1
                if len(L)==8:
                    f=any(sum(X[i][b] for i in L)!=0 for b in J if b!=a)
                    if f:assert sorted(12*x for x in v)==[m]*4+[2*m]*4
                    C['split8' if f else 'balanced8']+=1
        assert count>=len(B)-24;C['banks']+=1;C['dependencies']+=count
    C['codes']+=1;C['full52']+=len(W)==52
R=[int(w,2) for w in Path('control-52.txt').read_text().split()];assert len(R)==len(set(R))==52
assert all((a^b).bit_count()>=12 for a,b in combinations(R,2))
for a in (0,12,24):
    V=[v^((v.bit_count()%2)<<a) for v in R];check(V)
    for n in (6,18,30,42,50):check(V[:n],False)
for f in ('double-star','triangle18','triple21'):check(json.loads(Path(f+'.json').read_text()))
check(json.loads(Path('double-star.json').read_text())[:5])
check([0,(1<<24)-1,((1<<13)-1)|(1<<24)])
check([0,16777152,16515135,261688,14909895,1867775,31191486])
check([0,16773120,16519104,262080,14913535,14708799,1867320,2064839,31418876])
check([0,11889365,14267238,7133619,1981560,11228845,13078302,7529931,33554304])
assert C['full52']==3 and all(C[t] for t in ('degree4','24tax','pin','six','split8','balanced8','outer18'))
print('PASS',dict(C))