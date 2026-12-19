#!/usr/bin/env python3
"""Build and independently verify the 52-word Paley conference control.

GF(25)=GF(5)[t]/(t^2+t+2), t^2=4t+3.  Q[x,y]=chi(y-x).
The two triangular sign choices give 25 rows each, with zero diagonals;
add the all-zero and all-one words.  No downloaded words are used.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

F = [(a, b) for a in range(5) for b in range(5)]
def add(x, y): return ((x[0] + y[0]) % 5, (x[1] + y[1]) % 5)
def neg(x): return ((-x[0]) % 5, (-x[1]) % 5)
def mul(x, y):
    return ((x[0]*y[0] + 3*x[1]*y[1]) % 5,
            (x[0]*y[1] + x[1]*y[0] + 4*x[1]*y[1]) % 5)
squares = {mul(x, x) for x in F if x != (0, 0)}
assert len(squares) == 12
chi = lambda x: 0 if x == (0, 0) else (1 if x in squares else -1)
Q = [[chi(add(y, neg(x))) for y in F] for x in F]
assert all(Q[i][i] == 0 for i in range(25))
assert all(Q[i][j] == Q[j][i] for i in range(25) for j in range(25))
assert {sum(Q[i][k]*Q[j][k] for k in range(25))
        for i in range(25) for j in range(25) if i != j} == {-1}
plus = [[0 if i == j else int(Q[i][j] == 1) for j in range(25)] for i in range(25)]
minus = [[0 if i == j else int(Q[i][j] == -1) for j in range(25)] for i in range(25)]
words = [[0]*25] + plus + minus + [[1]*25]
strings = [''.join(map(str, row)) for row in words]
assert len(strings) == len(set(strings)) == 52
assert all(len(s) == 25 and set(s) <= {'0', '1'} for s in strings)
distances = [sum(a != b for a, b in zip(words[i], words[j]))
             for i, j in combinations(range(52), 2)]
assert len(distances) == 1326 and min(distances) >= 12
assert Counter(distances) == Counter({12: 950, 13: 50, 14: 300, 24: 25, 25: 1})
# Independent bitwise check on the serialized strings, not the construction arrays.
raw = [[int(c) for c in s] for s in strings]
assert all(sum((a-b)**2 for a, b in zip(raw[i], raw[j])) ==
           sum(a != b for a, b in zip(raw[i], raw[j])) >= 12
           for i, j in combinations(range(52), 2))
out = Path(__file__).resolve().parent
(out/'control-52.txt').write_text('\n'.join(strings)+'\n')
summary = {'length': 25, 'count': 52, 'minimum_distance': min(distances),
           'distance_histogram': dict(sorted(Counter(distances).items())),
           'construction': 'Paley conference order 26 over GF(5)[t]/(t^2+t+2)',
           'status': 'valid control; not an upper-bound proof'}
(out/'control-summary.json').write_text(json.dumps(summary, indent=2)+'\n')
(out/'control-52.json').write_text(json.dumps({'words': strings, **summary}, indent=2)+'\n')
print(json.dumps(summary, indent=2))
