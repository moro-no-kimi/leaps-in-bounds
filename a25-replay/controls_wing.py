"""Direct geometric controls, including actual three-arm 21-word subsets.
The complete five-arm antecedent is NOT assumed on any smaller code.
"""
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import json
C=Counter()
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def norm(x):return dot(x,x)
def check(W):
    I=range(len(W));J=range(25)
    assert all(0<=w<2**25 for w in W) and len(set(W))==len(W)
    X=[[1-2*int(a) for a in format(w,'025b')] for w in W]
    D=[[sum(a!=b for a,b in zip(x,y)) for x in X] for y in X]
    assert all(D[i][j]==(W[i]^W[j]).bit_count() and 12<=D[i][j]<=24 and not D[i][j]%2 for i,j in combinations(I,2))
    C['codes']+=1;C['pairs']+=len(W)*(len(W)-1)//2
    if len(W)==52:C['full52']+=1
    F=[{k for k in I if D[i][k]==18} for i in I]
    S={i:tuple(2*X[i][a]+sum(X[k][a] for k in F[i]) for a in J) for i in I if len(F[i])==5}
    C['stars']+=len(S)
    for i,s in S.items():
        assert set(s)<={1,-1} and dot(s,X[i])==-5 and norm(s)==25 and all(dot(s,X[k])==7 for k in F[i])
        T={k for k in I if D[i][k]==16};assert len(T)<=3
        if len(T)!=3:continue
        L={j:F[j]-{i} for j in F[i] if j in S}
        if not L:continue
        C['partial_fans']+=1
        assert all(D[j][t]==12 for j in F[i] for t in T)
        for j,V in L.items():
            assert len(V)==4 and all(D[v][w]==12 for v in V for w in F[i]-{j}|T|{i})
            assert all(dot(S[j],X[k])==-5 for k in F[i]) and all(dot(S[j],X[k])==-1 for k in T)
        for j,k in combinations(L,2):
            assert not L[j]&L[k]
            gap=sum((D[v][w]-12)//2 for v in L[j] for w in L[k])
            assert dot(S[j],S[k])==25-4*gap and (S[j]==S[k])==(gap==0)
            C['different' if gap else 'same']+=1
        for t in set(S[k] for k in L):
            A=[a for a in J if t[a]==s[a]==-X[i][a]];assert len(A)==3
            for a in A:
                sig=X[i][a];j,=[k for k in F[i] if X[k][a]==sig]
                G=[k for k in L if S[k]==t and k!=j]
                assert all(sum(X[v][a] for v in L[k])==0 for k in G)
                W0=[X[i][b]+sum(X[k][b] for k in F[i]-{j})+t[b] for b in J]
                B=[sum(X[v][a]*X[v][b] for k in G for v in L[k]) for b in J]
                V=[sig*x-2*y for x,y in zip(B,W0)]
                assert W0[a]==-4*sig and norm(W0)==48 and dot(B,W0)==0
                assert B[a]==4*len(G) and norm(B)==96*len(G)
                assert all(dot(V,X[k])==8 for k in T) and norm(V)==192+96*len(G)
                assert V[a]==sig*(8+4*len(G)) and V[a]**2<norm(V)
                C['projection'+str(len(G))]+=1
R=[int(w,2) for w in Path('control-52.txt').read_text().split()];assert len(R)==52
for site in (0,12,24):
    W=[v^((v.bit_count()%2)<<site) for v in R]
    for k in (6,14,22,30,38,46,52):check(W[:k])
for f in ('double-star','triangle18','triple21'):check(json.loads(Path(f+'.json').read_text()))
for W in [[0, 33547248, 33496974, 33095277, 29883739, 4193463, 17488894, 10893309, 5844987, 1303133, 3097035, 4516325, 5673875, 7489254, 9225843, 9898358, 11117230, 12077973, 17131414, 18682597, 19951987], [0, 33547248, 33496974, 33095277, 29883739, 4193463, 19053566, 9328637, 5844987, 1302893, 4497191, 7476319, 9499347, 10513807, 14766954, 19449203, 21260533, 25761855, 28576601, 29460188, 30024519], [0, 33547248, 33496974, 33095277, 29883739, 4193463, 19053566, 9328637, 5844987, 4487823, 5427827, 8759925, 9477575, 14814271, 17405471, 19685499, 21030325, 27347913, 29656810, 30024519, 30478716]]:
    check(W);check([w^0x1f04131 for w in W])
# Independent cut-size arithmetic on all nonconstant five-label assignments.
for f in product(range(5),repeat=5):
    if len(set(f))>1:
        assert sum(x!=y for x in f for y in f)>=8 and all(any(x!=y for y in f) for x in f)
        C['cuts']+=1
assert C['full52']==3 and all(C[n] for n in ['projection0','projection1','projection2','same','different'])
print('PASS',dict(C))