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
# Only actual edges supplied: 18 and 20. Other distances and rooted Q are budgets, not a placement.
l=[b[i]+2*c[i]+3*D[i]+4*e[i] for i in I];H=[78-4*v for v in l]
p=[15+b[i]-3*D[i]-8*e[i] for i in I];S=sum(p);A=sum(H);V=norm(H);B=972-3*A-8*S
W=sum(2*max(0,-6-h) for h in H);deficit=270-sum(D);delta=3*S-deficit
N=[54*53-sum(b)-sum(c)-sum(D)-sum(e),sum(b),sum(c),sum(D),sum(e),0,0]
assert (A,B,V,S,sum(Q))==(36,624,2040,30,612)
assert not any(v%2 for v in N) and 188<=sum(D)<=268 and 46<=(edges:=sum(D[i]==D[j]==5 and b[i]+b[j]<=1 for i in I for j in G[i]))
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
# Explicit residual column matrix. Switch the two endpoints of a single negative edge.
s=[2]*9+[0]*16
def direction(a,b):
    if s[a]!=s[b]:return 0
    if a==b:return 1
    return -1 if min(a,b)<2 else 1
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
# Independent obstruction to combining these scalar data. For M=54, W_i=7X_i+P_i X=(s-2Z X_i)/4.
# For each oriented row, test every class under permutations of active groups 2+7 and the 16 balanced sites.
possible=Counter()
for a,b0,c0 in product(range(3),range(8),range(17)):
    x=[1]*a+[-1]*(2-a)+[1]*b0+[-1]*(7-b0)+[1]*c0+[-1]*(16-c0)
    h=dot(x,s);t=(78-h)//4
    w4=[u-2*v for u,v in zip(s,mul(Z,x))]
    if any((v-4*(7+t))%8 for v in w4):continue
    if dot(x,w4)!=4*(115-7*t):continue # p=0
    q64=16*(t*t-50*t+745)-norm(w4)
    if q64>=0 and q64%128==0:possible[h,q64//64]+=1
print('One-column-pattern family only: score-zero (H,Q_i) options',sorted(possible))
assert (2,8) not in possible and any((H[i],Q[i],p[i])==(2,8,0) for i in I)
assert (S,A)==(30,36) and sum(Q)<636 # fails the new ninePressure theorem
print('NOT a witness: no placement of 14/16-edges. Even the selected column matrix cannot realize the scalar rows.')