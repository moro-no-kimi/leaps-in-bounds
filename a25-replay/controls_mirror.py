"""Independent sign-vector, selector, matching and split-corner controls. No 54-only cap applied to smaller codes."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import random
C=Counter();rng=random.Random(251218);J=range(25)
def test(W,corner=False):
    m=len(W);I=range(m)
    assert len(set(W))==m and all(v.bit_length()<=25 and v>=0 and v.bit_count()%2==0 for v in W)
    X=[[1-2*((v>>a)&1) for a in J] for v in W]
    s=list(map(sum,zip(*X)));A=sum(t*t for t in s);k=s.count(2)+s.count(-2)
    H=[sum(t*u for t,u in zip(s,r)) for r in X]
    D=[[sum(t!=u for t,u in zip(x,y)) for y in X] for x in X]
    assert all(12<=D[i][j]==(W[i]^W[j]).bit_count()<=24 for i,j in combinations(I,2))
    P=[[max(0,(v-12)//2) for v in row] for row in D]
    b,c,d,t,l=([r.count(h) for r in D] for h in (14,16,18,20,22))
    assert max(d)<=5 and all(t[i]+l[i]<=1 for i in I)
    M=[next((j for j in I if D[i][j]>=20),i) for i in I]
    F={i for i,j in enumerate(M) if t[i] and d[i]+d[j]==5};L=len(F)
    assert L%2==0 and all(M[M[i]]==i for i in I)
    def select(T):
        f=[int(i in T) for i in I];z=[sum(X[i][a] for i in T) for a in J]
        E=sum((u-v)**2 for u,v in zip(s,z));B=sum((2*f[i]-1)*b[i] for i in I)
        G=sum(P[i][M[i]]*f[M[i]] for i in T);R=sum(H[i] for i in T)
        assert 2*R+4*B+4*G+E<=len(T)**2+24*len(T)+A
        assert E==sum(25-2*D[i][j] for i in I if i not in T for j in I if j not in T)
        C['selectors']+=1;return E
    for z in [set(I),set(),{i for i in I if M[i]!=i}]+[{i for i in I if rng.getrandbits(1)} for _ in range(7)]:select(z)
    E=select(F)
    for i in F:
        j=M[i];assert j in F and c[i]+c[j]<=3
        assert H[i]+H[j]+4*(b[i]+b[j])>=2*m-68;C['crownTips']+=1
    assert (2*m-76)*L+E<=L*L+A+4*sum(b)
    C['inputs']+=1;C['full52']+=m==52;C['short']+=sum(t);C['long']+=sum(l)
    if any(24 in row for row in D):C['has24']+=1;return
    if corner:
        assert m>=8 and all(X[i][24]==1 for i in range(8))
        assert all(sum((1+(i>=4))*X[i][a] for i in range(8))==0 for a in range(24))
        assert not W[0]^W[1]^W[2]^W[3]
        for i,j in combinations(range(4),2):
            r,h=set(range(4))-{i,j};assert D[i][j]==D[r][h];C['mirror']+=1
        if any(M[i]!=i and M[i]<8 for i in range(4)):
            assert all(i!=M[i]<4 for i in range(4));C['closedFour']+=1
    # The slack and payment lemmas assume the proved 5-tip cutoff, not true for arbitrary sizes.
    if any(t[i] and d[i]+d[M[i]]>5 for i in I):C['outsidePremise']+=1;return
    w=[10-d[i]-d[j]-5*t[i]-10*l[i] for i,j in enumerate(M)]
    U=sum(5-d[i] for i,j in enumerate(M) if i==j and d[i]<=3);R=d.count(4);Z=sum(t[i] for i in I if not d[i])
    assert min(w)>=0 and sum(w)==2*(5*m-sum(d))-5*sum(t)-10*sum(l)
    assert 2*(U+R)+max(4*Z,sum(t)-L)<=sum(w);C['loose']+=1
    assert all(sum(all(D[i][j]!=18 or X[i][a]==X[j][a] for j in I) for a in J)<=1 for i in I if d[i]>=2)
    if max(map(abs,s))<=2:
        for i,j in combinations(I,2):
            assert H[i]+H[j]<=4*(25-D[i][j])
            if H[i]+H[j]==4*(25-D[i][j]):
                assert all(X[i][a]!=X[j][a] or X[i][a]*s[a]==2 for a in J);C['tight']+=1
    for a in J:
        for u in (-1,1):
            T={i for i in I if X[i][a]==u};O=set(I)-T
            load=sum(M[i]!=i for i in T)
            if all(i in T or j in T for i,j in enumerate(M) if i!=j):assert 2*load>=sum(t)+sum(l)
            for i in T:
                j=M[i]
                if i!=j and j in T:
                    f=lambda v,w:max(0,4-b[v]-max(0,b[w]-4))
                    assert f(i,j)+f(j,i)==max(0,8-b[i]-b[j]);C['clip']+=1
                if i!=j and all(D[i][r]<18 for r in O):assert j in T and d[i]==0;C['blocked']+=1
W=[int(v,2) for v in Path('control-52.txt').read_text().split()]
assert len(W)==len(set(W))==52 and min((x^y).bit_count() for x,y in combinations(W,2))==12
for a in (0,12,24):
    Q=[v^((v.bit_count()%2)<<a) for v in W]
    for n in (6,14,28,38,50,52):test(Q[:n])
    U=[]
    for v in Q:
        if all((v^w).bit_count()!=24 for w in U):U.append(v)
    test(U)
H=[0,16773120,16519104,262080,14913535,14708799,1867320,2064839,31418876];test(H,True)
test([0,16777200,16760844,16380,15744523,1048071,16253434,508405],True)
for Q in [[0,1048575,33554180,33546490,33300473,32531211,32605237,32643270],[0,4194303,32151649,31269059,32686470,32314124,31106584,32853040,30109479,30727759,31669470,30206460,30626809,31766451]]:
    for n in range(2,len(Q)+1):test(Q[:n])
    for i in range(2,len(Q)):test(Q[:i]+Q[i+1:])
assert C['full52']==3 and all(C[t] for t in ('crownTips','short','long','mirror','closedFour','loose','outsidePremise','tight','clip','blocked'))
print('PASS selective square and mirror controls',dict(C))