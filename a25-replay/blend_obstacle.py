"""A surviving *separate* profile, and a joint row obstruction. Not a code.
No numerical solver; independently reconstruct graph and all declared scalar tests.
"""
from itertools import combinations,product
from pathlib import Path
from collections import Counter
I=range(54);J=range(25)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mul(A,x):return [dot(v,x) for v in A]
def norm(x):return dot(x,x)
# Affine-plane bipartite incidence with four edges replaced by eight.
G=[set() for i in I];far=[(25,26),(52,53)]
for a,b in product(range(5),repeat=2):
    i=5*a+b
    for c,d in product(range(5),repeat=2):
        if b==(c*a+d)%5 and (a or c or b==4):G[i].add(27+5*c+d)
for i in range(4):G[i].add(52+i//2);G[25+i//2].add(27+i)
for i in range(27):
    for j in G[i]:G[j].add(i)
D=[len(g) for g in G];e=[int(i in sum(far,())) for i in I]
assert all(len(G[i]&G[j])<=1 for i,j in combinations(I,2))
assert all(len(G[i])==5-3*e[i] and all((i<27)!=(j<27) and i in G[j] for j in G[i]) for i in I)
assert all(not G[i]&G[j] and j not in G[i] for i,j in far)
labels=list(map(int,'433320211022211101020222255433421112220200012122210255'));assert len(labels)==54
b,c,Q=map(list,zip(*[[(0,1,0),(0,2,8),(1,2,24),(0,3,0),(2,3,12),(0,4,0)][t] for t in labels]))
assert all((labels[i]==5)==e[i] for i in I)
for v in [k for k in I if labels[k]==2][:12]:Q[v]+=6
# Only actual edges supplied: 18 and 20. Other distances and rooted Q are budgets, not a placement.
l=[b[i]+2*c[i]+3*D[i]+4*e[i] for i in I];H=[78-4*v for v in l]
p=[15+b[i]-3*D[i]-8*e[i] for i in I];S=sum(p);A=sum(H);V=norm(H);B=972-3*A-8*S
W=sum(2*max(0,-6-h) for h in H);deficit=270-sum(D);delta=3*S-deficit
N=[54*53-sum(b)-sum(c)-sum(D)-sum(e),sum(b),sum(c),sum(D),sum(e),0,0]
assert (A,B,V,S,sum(Q))==(36,624,2040,30,684)
assert not any(v%2 for v in N) and 196<=sum(D)<=268 and 46<=(edges:=sum(D[i]==D[j]==5 and b[i]+b[j]<=1 for i in I for j in G[i]))
assert 0<=S<=32 and A<=132 and B>=576 and B+5*A>=800
assert A+B==16*sum(k*(k-1)//2*v for k,v in enumerate(N))-13932
assert 1729+8*S<=V-20*A+1944 and 4*norm(b)<=sum(b)*(sum(b)+2)
assert dot(b,H)**2<=A*(sum(b)**2+16*norm(b)+4*sum(b))
assert 7*W+20*deficit<=100*S and W+32*deficit<=72*S+2*A+648 and delta>=6
assert 2*sum(Q)<=6*(A+324+36*S-16*deficit)+21*S-38*delta and sum(Q)%6==0
cap=8*B+4*(V-54*A)+A*A
for i in I:
    h=H[i];t=l[i];q=Q[i];z=2*t+15-p[i]
    assert max(abs(h),0)<=18 and 4*(2*(36-6*h-16*p[i])+h*h)<=cap
    assert q>=0 and not q%2 and all(4*q+25*((t+r)%2)<=25*r*r+2*r*(t-4*z)+t*t+24*z for r in range(-3,26))
    assert 2*q<=6*(h+6+36*p[i]-16*(5-D[i]))+21*p[i]-38*(3*p[i]-5+D[i])
    if D[i]==5:
        # No complete fan antecedent in this graph.
        assert c[i]<=3 and (c[i]<3 or any(D[j]<5 for j in G[i]))
        if b[i]==0:assert q<=24*(3-c[i]) and q%4==0
        F=2*h+sum(H[j] for j in G[i]);assert abs(F)<=18
        assert 4*(612-32*h-128*p[i]-32*sum(p[j] for j in G[i])+(F+6)**2)<=cap
for i,j in far:
    assert D[i]+D[j]==4 and c[i]+c[j]==8 and 3*D[i]+c[i]==3*D[j]+c[j]==10
    assert p[i]+p[j]==2 and 8*S+12*(H[i]+H[j])<=496
    for r in range(3,26):
        L=l[i]+l[j];m=r+4
        assert 4*(Q[i]+Q[j])+25*(L%2)<=L*L+(4*r+48-16*m)*L+(8*m-24)*(p[i]+p[j])+30*(24-8*m)+384*r+20*r*r+512
# Explicit residual column matrix. Active 2+7 split and a negative four-cycle on quiet sites.
s=[2]*9+[0]*16
def direction(a,b):
    if s[a]!=s[b]:return 0
    if a==b:return 1
    if min(a,b)<2:return -1
    return -1 if a in range(9,13) and b in range(9,13) and abs(a-b)%2 else 1
Z=[[direction(a,b) for b in J] for a in J]
R=[[2*Z[a][b]-2*(a==b) for b in J] for a in J]
assert norm(s)==A and sum(map(norm,R))==2*B and V==54*A+dot(s,mul(R,s))
assert all((R[a][b]-s[a]-s[b]+54)%4==0 for a,b in combinations(J,2))
assert all(row.count(-1)%2==0 for row in Z)
cube=sum(dot(row,mul(R,row)) for row in R)
assert cube+64*sum(Q)==186624-306*A-180*B+3*V
for r in [1,2,3]:
    assert sum((r*R[a][b]+s[a]*s[b])**2 for a in J for b in J)==2*r*r*B+2*r*(V-54*A)+A*A>=4*A+(1152 if r%2 else 1914-2*B)
print('PASS separate profile only; ordered counts 12..24',N,'A B V S Q tr(R^3) qualifying',A,B,V,S,sum(Q),cube,edges)
assert sum(Q)>=636 and 2*sum(Q)<=6*(A+324)+135*S-66*deficit
assert all(2*Q[i]<=6*H[i]+36+135*p[i]-66*(5-D[i]) for i in I)
assert all(Q[i]+Q[j]<=8 for i,j in far)
print('clean rows',sum(v==0 and w==5 for v,w in zip(p,D)),'mixed shadow antecedents',sum(D[i]==D[j]==5 and c[i]==3 for i in I for j in G[i]))
# A distinct joint test of exactly this chosen 2Z = T - 52I and column-sum vector s.
# Test all sign-row orbits under permutations of each twin class (do not require even weight).
# Clean roots have H=18-8c. The pulse w=2Zx-s=-4(7x+PX), with ten sites
# where x matches its star sign; at those and only those w-8c vanishes mod 16.
possible=Counter();before=Counter();orbits=0
for a,b0,p0,q0,r0 in product(range(3),range(8),range(3),range(3),range(13)):
    x=[-1]*25;orbits+=1
    for group,k in zip(([0,1],list(range(2,9)),[9,11],[10,12],list(range(13,25))), (a,b0,p0,q0,r0)):
        for idx in group[:k]:x[idx]=1
    h=dot(x,s);t=(78-h)//4;c0=(18-h)//8
    if h not in [18,10,2,-6]:continue
    w=[2*v-u for u,v in zip(s,mul(Z,x))]
    if any((v+4*(7+t))%8 for v in w) or dot(x,w)!=-4*(115-7*t):continue
    q64=16*(t*t-50*t+745)-norm(w)
    if q64<0 or q64%256:continue
    before[h,q64//64]+=1
    if sum((v-8*c0)%16==0 for v in w)!=10:continue
    possible[h,q64//64]+=1
print('twin-class representatives',orbits,'clean before mod16',dict(before),'after',dict(possible))
assert orbits==2808 and before and not possible
print('NOT a code: 14/16 placements and shadow compatibility are not supplied.')
# Verify all inputs defining the excluded family explicitly for the four-cycle model.
f=[-1,-1]+[1]*7+[0]*16;h=[0]*9+[1]*16
U=range(2,9);V0=range(13,25)
E=[[2*Z[a][b]-2*f[a]*f[b]-2*h[a]*h[b]+4*int({a,b}=={0,1}) for b in J] for a in J]
assert all(abs(f[a])+abs(h[a])==1 and s[a]==2*f[a]*(1-2*(a<2)) for a in J)
assert len(U)>=7 and len(V0)>=11 and all(f[a]!=0 and a not in (0,1) for a in U)
assert all(f[a]==0 and not any(E[a]) for a in V0)
assert all((not f[a] or not any(E[a])) and sum(map(abs,E[a]))<16 for a in J)
print('SmallPatch: ordinary',len(U),'unchanged quiet',len(V0),'largest error row',max(sum(map(abs,r)) for r in E))
# The 11-site assumption matters for the row argument: change C4 to C8.
# This is just one compatible root, not a compatible set of 54 or a new scalar profile.
E8=[[ -4*int(9<=a<17 and 9<=b<17 and (a-b)%8 in (1,7)) for b in J] for a in J]
L8=[[2*f[a]*f[b]+2*h[a]*h[b]-4*int({a,b}=={0,1})+E8[a][b] for b in J] for a in J]
X8=[-1 if j in (0,1,7,8,9,10,11,13,15,22,23,24) else 1 for j in J]
w=[v-u for v,u in zip(mul(L8,X8),s)]
c8=2;q8=24;t8=15+2*c8
assert X8.count(-1)%2==0 and dot(s,X8)==18-8*c8 and dot(w,X8)==-4*(115-7*t8)
assert norm(w)==16*(t8**2-50*t8+745-4*q8) and q8%4==0
assert all((v-8*c8)%16 in (0,8) for v in w)
mask=[1 if (v-8*c8)%16==0 else -1 for v in w]
assert mask.count(1)==10 and all(abs(v*a+4*(1+3*b))<=8*c8 for v,a,b in zip(w,X8,mask))
print('8-cycle: unperturbed quiet rows',sum(not any(E8[a]) for a in range(9,25)),
      'one compatible algebraic clean row; not a code or proof of realizability')
