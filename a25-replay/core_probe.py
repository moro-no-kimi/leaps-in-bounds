"""Find one actual ten-row double star; not a search over codes of size 54."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import json

def generate():
    full=(1<<25)-1
    diff=(1<<18)-1
    cells=list(combinations(range(4),2))+[(i,) for i in range(4) for _ in range(3)]
    left=[full ^ (1<<(18+i)) ^ sum(1<<j for j,t in enumerate(cells) if i in t) for i in range(4)]
    right=[]
    def rec(k):
        if k==4:
            yield right[:];return
        for c in pools[k]:
            if all((c^y).bit_count()==12 for y in right):
                right.append(c);yield from rec(k+1);right.pop()
    for overlap in [4,3,2,1]:
        pools=[]
        for i in list(range(overlap))+list(range(4,8-overlap)):
            p=[]
            for t in combinations(range(18),6):
                y=full ^ diff ^ (1<<(18+i)) ^ sum(1<<j for j in t)
                if all((x^y).bit_count()==12 for x in left):p.append(y)
            pools.append(p)
        for r in rec(0):
            yield [0,diff]+left+r

def audit(words):
    assert len(words)==len(set(words))==10 and all(0<=x<2**25 for x in words)
    for i,j in combinations(range(len(words)),2):
        d=sum(((words[i]>>a)&1)!=((words[j]>>a)&1) for a in range(25))
        assert d==(18 if (i,j)==(0,1) or (i==0 and 2<=j<6) or (i==1 and 6<=j<10) else 12)
    for i in range(2):
        arms=[x for x in words if (x^words[i]).bit_count()==18]
        assert len(arms)==5
        assert Counter(sum((x^words[i])>>a&1 for x in arms) for a in range(25))=={3:10,4:15}
    print('PASS exact 10-row double star, 45 pair distances, both 5-stars saturated')
if __name__=='__main__':
    w=next(generate());audit(w);print(w)
    Path(__file__).with_name('double-star.json').write_text(json.dumps(w)+'\n')
