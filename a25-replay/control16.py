"""A non-vacuous positive control on the local shape; NOT a 54-row code."""
from itertools import combinations
from collections import Counter
import json
from pathlib import Path
rows=json.loads(Path(__file__).with_name('double-star.json').read_text())
rows.extend([20752254,12473085,8231355,20924994,12401796,8316161])
assert len(rows)==len(set(rows))==16 and all(0<=r<2**25 for r in rows)
bits=[list(map(int,format(x,'025b'))) for x in rows]
d=[[sum(x!=y for x,y in zip(a,b)) for b in bits] for a in bits]
assert all(d[i][j]==(rows[i]^rows[j]).bit_count() for i,j in combinations(range(16),2))
h=Counter(d[i][j] for i,j in combinations(range(16),2))
assert h=={12:102,14:3,16:6,18:9}
assert d[0][1]==18
for i in [0,1]:
    a=[j for j in range(16) if d[i][j]==18]
    b=[j for j in range(16) if d[i][j]==16]
    assert len(a)==5 and len(b)==3 and not d[i].count(14) and max(d[i])==18
    assert all(d[u][v]==12 for u,v in combinations(a+b,2))
    X=[[1-2*t for t in r] for r in bits]
    for z in range(25):
        y=sum(X[j][z] for j in a)
        assert abs(2*X[i][z]+y)==1
        assert abs(3*X[i][z]+y+sum(X[j][z] for j in b))==1
# Only an ordered aggregate profile for m=54, not a witness.
m=54;n12,n16,n18=2476,116,270
assert n12+n16+n18==m*(m-1)
A=m*(m+24)-4*(2*n16+3*n18)
B=16*n16+48*n18-13932-A
assert (A,B)==(44,840) and B>=576 and B+5*A>=800 and 3*A+B==972
print('PASS local 16-word control:',dict(h),'; separate 54-row arithmetic profile A,B:',A,B)
