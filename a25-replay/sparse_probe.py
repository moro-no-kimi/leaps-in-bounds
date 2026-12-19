"""Probe degree and 18-neighbor constraints only. Does not construct distances or a code."""
from random import Random
from math import exp
from itertools import combinations
from collections import Counter
rng=Random(48718);S=[0,1,3,7,12]
U=range(54);G=[[(i+v)%27+27 for v in S] for i in range(27)]+[[(i-v)%27 for v in S] for i in range(27)]
assert all(len(set(G[i])&set(G[j]))<=1 for i,j in combinations(U,2))
# x in 0,1,2 encodes (b,c)=(0,2),(0,1),(3,2)
h=[2,10,-10];bb=[0,0,3];cc=[2,1,2]
A=52;B=576;V=1944;cap=8*B+4*(V-54*A)+A*A
L=26
def cost(i):
 v=2*h[x[i]]+sum(h[x[j]] for j in G[i]);q=sum(bb[x[j]] for j in G[i]);c=cc[x[i]]
 return max(abs(v)-L,0)+max(36+256*c-32*q+(v+6)**2-cap//4,0)//8
for run in range(12):
 x=[0]*36+[1]*8+[2]*10;rng.shuffle(x);co=list(map(cost,U));best=sum(co)
 for step in range(20000):
  if best==0:break
  i,j=rng.sample(U,2)
  if x[i]==x[j]:continue
  x[i],x[j]=x[j],x[i];ch=set(G[i]+G[j]+[i,j]);y={k:cost(k) for k in ch};d=sum(y[k]-co[k] for k in ch)
  if d<=0 or rng.random()<exp(-d/(0.1+16*(1-step/20000)**2)):
   best+=d
   for k in ch:co[k]=y[k]
  else:x[i],x[j]=x[j],x[i]
 print('run',run,'cost',best)
 if best==0:print(''.join(map(str,x)));break
