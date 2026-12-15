"""Contrast joint and single-coordinate tests in the finite 12-cycle model."""
from fractions import Fraction
from pathlib import Path
from check_obstruction import data, partitions, N
import json, math

coeff = [10000, -5582, 2204, -133, -892, -368, 3140, -1212, 57, 212,
         340, -52, -478, 323, 111, 588, -562, 159, -3252, 2232, -1215,
         459, -322, 1340, 44, 564, -300, -2514, 1408, -565, 295, 173,
         -642, -22, 193, -1429, 400, -147, -521]


def verify():
    rows, cols, weights, _ = data()
    assert len(rows) == len(coeff)
    pp = list(partitions(N))
    good = [len(p) <= 3 and len(q) <= 3 for j,p in enumerate(pp) for q in pp[:j+1]]
    for flag,c in zip(good,cols):
        assert sum(coeff[k]*v for k,v in c.items()) <= 10000*int(flag)
    mass = math.factorial(N)**2
    t = [sum(c[k]*w for c,w in zip(cols,weights)) for k in range(len(rows))]
    gain = sum(x*y for x,y in zip(coeff,t))
    cost = sum(abs(x)*y for x,y in zip(coeff[1:],t[1:]))
    assert Fraction(gain,10000*mass) == Fraction(23233,600000)
    print('Joint lower bound', Fraction(gain,10000*mass))
    print('Tolerated relative moment error strictly below', Fraction(gain,cost),float(gain/cost))
    cert = json.loads(Path(__file__).with_name('single_moments.json').read_text('utf8'))
    supp = {int(k):Fraction(*v) for k,v in cert.items()}
    assert all(0 <= i < len(cols) and not good[i] and w >= 0 for i,w in supp.items())
    assert sum(supp.values()) == mass
    for (d,e),k in rows.items():
        if not d or not e:
            assert sum(w*cols[i][k] for i,w in supp.items()) == t[k]
    print('Single-coordinate tests admit mass 0 on target. Support size',len(supp))


if __name__ == '__main__':
    verify()
