"""Exact integer obstruction to separate profile inequalities, NOT a binary code or joint Gram realization."""
from itertools import combinations
from collections import Counter
I=range(54); J=range(25); D=(0,1,3,7,12)
G=[[(i+v)%27+27 for v in D] for i in range(27)]+[[(i-v)%27 for v in D] for i in range(27)]
assert all(i not in G[i] and len(set(G[i]))==5 and all(i in G[j] for j in G[i]) for i in I)
assert all(len(set(G[i])&set(G[j]))<=1 for i,j in combinations(I,2))
x=list(map(int,'022000100020001000000211010011000020000000200200012022'))
assert len(x)==54
b=[[0,0,3][i] for i in x]; c=[[2,1,2][i] for i in x];H=[18-4*t-8*u for t,u in zip(b,c)]
N=sum(b);C=sum(c); A=sum(H);V=sum(u*u for u in H);B=972-3*A-8*N;S=N
assert (N,C,A,B,V)==(30,100,52,576,1944) and A==972-4*N-8*C
Q=sum(i*i for i in b);cap=8*B+4*(V-54*A)+A*A
assert V-20*A+1944>=1729+8*N and 4*Q<=N*(N+2)
assert 2*(V-20*A+1944)+128*min(c)*(108-C)<=36*A+156*N+N*N
assert sum(i*j for i,j in zip(b,H))**2<=A*(N*N+16*Q+4*N)
F=[2*H[i]+sum(H[j] for j in G[i]) for i in I]
for i in I:
 h=b[i];R=N-2*h
 assert R>=0 and 4*Q<=4*(h*h+h)+(R+10)*R
 assert 4*(-144+16*h+96*c[i]+H[i]**2)<=cap
 assert 4*(36+256*c[i]-32*sum(b[j] for j in G[i])+(F[i]+6)**2)<=cap
assert sum(F)==7*A and max(map(abs,H+F))<=26
assert 4*(54*(1944+256*C-160*N)+(7*A+324)**2)<=54**2*cap
edges=sum(b[i]+b[j]<=1 for i in I for j in G[i]);assert edges>=46
s=[2]*13+[0]*12; pos=set(list(combinations(range(13),2))[:12]);
T=[[0 if i==j or s[i]!=s[j] else (2 if tuple(sorted((i,j))) in pos else -2) for j in J] for i in J]
assert sum(z*z for z in s)==A and sum(T[i][j]**2 for i,j in combinations(J,2))==B
assert V==54*A+sum(s[i]*T[i][j]*s[j] for i in J for j in J)
assert all((T[i][j]-s[i]-s[j]+54)%4==0 for i,j in combinations(J,2))
for r in (1,2,3):
 assert sum((r*T[i][j]+s[i]*s[j])**2 for i in J for j in J)==2*r*r*B+2*r*(V-54*A)+A*A>=4*A+(1152 if r%2 else 1914-2*B)
print('PASS separate necessary checks ONLY. N14 N16 N18 A B V cap edges:',N,C,270,A,B,V,cap,edges)
print('18-neighbor signed sums:',dict(Counter(F)))
print('No 14/16 edge placement, joint sign matrix, complete metric or code supplied.')
