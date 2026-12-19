#!/usr/bin/env python3
"""Independent bit-level replay of the exploratory 52-word control."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

root = Path(__file__).resolve().parent
words = (root/'control-52.txt').read_text().split()
assert len(words) == len(set(words)) == 52
assert all(len(w) == 25 and set(w) <= {'0','1'} for w in words)
raw = [[int(c) for c in w] for w in words]
raw_ds = [sum(a != b for a,b in zip(raw[i],raw[j]))
          for i,j in combinations(range(52),2)]
assert min(raw_ds) >= 12
assert Counter(raw_ds) == Counter({12:950,13:50,14:300,24:25,25:1})

def parity(w):
    # Same assignment as Lean's parity: replace coordinate zero by rest parity.
    return [sum(w[1:]) % 2] + w[1:]
E = [parity(w) for w in raw]
D = [[sum(a != b for a,b in zip(E[i],E[j])) for j in range(52)]
     for i in range(52)]
assert all(D[i][j] >= 12 and D[i][j] % 2 == 0
           for i,j in combinations(range(52),2))
X = [[1-2*a for a in w] for w in E]
N = {d:sum(D[i][j] == d for i in range(52) for j in range(52))
     for d in (12,14,16,18,20,22,24)}
K = N[14]+2*N[16]+3*N[18]+4*N[20]+5*N[22]+6*N[24]
L = 2*N[16]+6*N[18]+12*N[20]+20*N[22]+30*N[24]
s = [sum(X[i][j] for i in range(52)) for j in range(25)]
A = sum(v*v for v in s)
dots = [[sum(X[i][k]*X[j][k] for k in range(25)) for j in range(52)]
        for i in range(52)]
energy = sum(v*v for row in dots for v in row)
B, rem = divmod(energy-25*52**2, 2)
assert rem == 0
assert A == 52*(52+24)-4*K
assert energy+2*A == 3*52**2+672*52+16*L
assert B == 8*L+4*K-12*52*(52-26)
assert A+B == 8*L-52*(11*52-336)
# The 52-row (mod 4 = 0) column case, not the 54-row theorem.
ones = [sum(w[j] for w in E) for j in range(25)]
k = sum(1-o%2 for o in ones)
assert B >= 4*k*(25-k)
checks = 0
for i,j in combinations(range(52),2):
    if D[i][j] == 24:
        for v in range(52):
            if v not in (i,j):
                assert D[i][v] in (12,14) and D[j][v] in (12,14)
                checks += 1
assert checks == 1300
print(json.dumps({'raw_min_distance':min(raw_ds), 'normalized_min_distance':min(
    D[i][j] for i,j in combinations(range(52),2)), 'N_ordered':N,
    'K':K,'L':L,'A':A,'B':B,'energy':energy,
    'far24_third_checks':checks, 'status':'all control checks passed'}, indent=2))
