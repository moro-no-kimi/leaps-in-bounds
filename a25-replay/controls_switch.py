"""Independent sign and distance checks. No completeness or 54-row conclusions."""
from itertools import combinations, product
from pathlib import Path
from collections import Counter
import json

def words(name):return json.loads(Path(name+'.json').read_text())
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def mul(X,Y):return [[dot(r,c) for c in zip(*Y)] for r in X]
def cube(M):return sum(dot(r,c) for r,c in zip(mul(M,M),M))
ct=Counter()
def test(W):
    m=len(W);I=range(m);J=range(25)
    assert len(set(W))==m and all(0<=w<2**25 for w in W)
    X=[[(-1)**int(q) for q in format(w,'025b')] for w in W]
    D=[[sum(a!=b for a,b in zip(x,y)) for x in X] for y in X]
    assert all(D[i][j]==(W[i]^W[j]).bit_count() and D[i][j]>=12 and D[i][j]%2==0 for i,j in combinations(I,2))
    s=list(map(sum,zip(*X))); E=[int(z%4==2) for z in s]
    T=mul(list(zip(*X)),X);U=[[T[a][b]-52*(a==b) for b in J] for a in J]
    P=[[(v-12)//2 if v else 0 for v in z] for z in D]
    for i in I:
        L,C,F=([j for j in I if D[i][j]==u] for u in (14,16,18))
        if len(F)!=5:continue
        ct['saturated']+=1;b=len(L);c=len(C)
        w=sum(P[j][k] for j in L for k in L);l=sum(D[j][k]==16 for j in C for k in L)
        for r in (3,4):
            assert 4*w+16*l+25*((r+1+c+b)%2)<=25*r*r+145+c*c+34*c+b*b+34*b-110*r-14*r*c-6*r*b+2*c*b
        for j in L:
            ct['touch']+=1
            q=sum(P[j][k] for k in F+C)
            for r in (1,2,3,4):
                if (r+c)%2:assert 8*q<=25*r*r+155+c*c+36*c-116*r-14*r*c
            if c<=2:assert q<=(3 if c==2 else 4)
        if b or c!=2 or max(D[i])>18:continue
        j,k=C;Z=[2*X[i][a]+sum(X[t][a] for t in F) for a in J]
        assert set(Z)<={-1,1} and dot(X[i],Z)==-5
        pulse=[dot(row,X[i])-u for row,u in zip(U,s)]
        assert pulse==[-4*(u+3*z+2*(v+w)) for u,z,v,w in zip(X[i],Z,X[j],X[k])]
        ct['tone']+=1
        if D[j][k]!=12 or not all(D[t][z]==12 for t in F for z in C):continue
        ct['pitch']+=1
        assert dot(X[j],Z)==dot(X[k],Z)==-9
        assert sum(abs(p)>=24 for p in pulse)==sum(u==v==w for u,v,w in zip(Z,X[j],X[k]))==2
        assert all(abs(p) in {0,8,16,24,32} and (abs(p) not in (0,16) or u==z) for p,u,z in zip(pulse,X[i],Z))
    if m%4==2:
        # Recenter at this control's own cardinality; never assume 54 or the target budget.
        V=[[T[a][b]-(m-2)*(a==b) for b in J] for a in J]
        M=[[(2 if V[a][b]>0 else -2)*(E[a]==E[b]) for b in J] for a in J]
        R=[[V[a][b]**2-M[a][b]**2 for b in J] for a in J]
        miss=sum(map(sum,R))//2;degs=list(map(sum,R));l=max(sum(E),25-sum(E))
        for a,b in product(J,repeat=2):
            assert R[a][b]>=0 and (V[a][b]-M[a][b])%4==0
            if a!=b:assert degs[a]+degs[b]<=miss+R[a][b]
            def edge(a,b):return R[a][b]*(4*sum(E[a]==E[b]==E[c] for c in J)+degs[b]+16-8*(E[a]==E[b])-R[a][b])
            assert edge(a,b)+edge(b,a)<=R[a][b]*(8*l+miss-16)
        for e in (0,1):assert sum(4*abs(V[a][b]-M[a][b]) for a in J if E[a]==e for b in J)<=miss
        assert 8*(cube(V)-cube(M))<=3*miss*(8*l+miss-16)
        ct['rounded']+=1
    ct['codes']+=1
raw=[int(w,2) for w in Path('control-52.txt').read_text().split()];assert len(raw)==52
for a in (0,12,24):
    norm=[w^((w.bit_count()%2)<<a) for w in raw];test(norm)
    for m in (6,14,22,30,38,46,50):test(norm[:m])
for f in ('double-star','triangle18','triple21'):test(words(f))
W=words('double-star')+[20752254,12473085,8231355,20924994,12401796,8316161];test(W)
for i in (0,1):
    for j in W:
        if (W[i]^j).bit_count()==16:test([u for u in W if u!=j])
for z in (21635016,921103,3853098):test(words('triangle18')+[z])
for z in (20401827,22486323,7673275,14010974):test(W[:6]+W[10:12]+[z])
assert ct['pitch'] and ct['touch'] and ct['rounded']
print('PASS actual codes including 52 at three parity sites',dict(ct))
# Enumerate all local product sizes including the enlarged cross case and all signs.
for a,b,c in product((0,1),repeat=3):
    def vals(i,j):return (-6,-2,2,6) if i==j else (-8,-4,0,4,8)
    for u,v,w in product(vals(a,b),vals(b,c),vals(c,a)):
        clip=lambda x,i,j:(2 if x>0 else -2)*(i==j)
        l,r,t=clip(u,a,b),clip(v,b,c),clip(w,c,a)
        e,f,h=u*u-l*l,v*v-r*r,w*w-t*t
        assert 8*u*v*w<=8*l*r*t+4*(a==b==c)*(e+f+h)+e*f+f*h+h*e
        for y,z in product((-2*a,2*a),(-2*c,2*c)):
            assert 18*l*r*t+3*l*y*r*z<=144*(a==b==c)+6*b*t*z*y
        ct['local']+=1
# Independent signed complete-matrix controls, including a switch just outside the bound.
J=range(16)
for n in range(9):
    bad=set((0,t) for t in range(1,n+1));M=[[(-1 if (min(a,b),max(a,b)) in bad else 1)*(-1)**(a+b) for b in J] for a in J]
    count=lambda a,b:sum(M[a][b]*M[b][c]*M[c][a]<0 for c in J)
    load=[sum(count(a,b) for b in J) for a in J];total=sum(load);q=min(load)
    assert total*2>=3*q*(30-q) and (total>259 or q<=7) and (total>159 or q<=4)
    if n==4:assert total>259 and q>7
    for a in J:
        for x in (M[0],M[5],[1]*16):
            for b in J:assert abs(dot(M[a],x)-M[a][b]*dot(M[b],x))<=2*count(a,b)
    ct['switch']+=1
print('PASS signed triple and switching controls',ct['local'],ct['switch'])