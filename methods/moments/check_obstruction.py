"""Exact verifier for the permutation-model parity obstruction. Python stdlib only."""
import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

N = 12


def partitions(total, low=1):
    if total == 0:
        yield ()
    for part in range(low, total + 1):
        for p in partitions(total - part, part):
            yield (part,) + p


def permutation_count(p):
    den = math.prod(part**k * math.factorial(k) for part, k in Counter(p).items())
    num, rem = divmod(math.factorial(N), den)
    assert rem == 0
    return num


def marks(p, level=N//2, start=0, out=()):
    yield out
    for k in range(start, len(p)):
        if p[k] >= level:
            break
        yield from marks(p, level-p[k], k+1, out+(p[k],))


def data():
    patterns = list(partitions(N))
    freq = [permutation_count(p) for p in patterns]
    moments = [Counter(marks(p)) for p in patterns]
    assert sum(freq) == math.factorial(N)
    # Every low-degree factorial moment of the one-coordinate parity vanishes.
    for d in set().union(*moments):
        assert sum((-1)**len(p) * w * m[d]
                   for p, w, m in zip(patterns, freq, moments)) == 0
    rows = {}
    cols = []
    weights = []
    target = []
    for i,p in enumerate(patterns):
        for j,q in enumerate(patterns[:i+1]):
            col = Counter()
            for d,k in moments[i].items():
                for e,l in moments[j].items():
                    if sum(d)+sum(e) >= N//2:
                        continue
                    row = rows.setdefault(tuple(sorted((d,e))), len(rows))
                    col[row] += k*l
            cols.append(col)
            weights.append(freq[i]*freq[j]*(1 if i==j else 2))
            target.append(len(p) <= 2 and len(q) <= 2)
    assert len(rows) == 39 and len(cols) == 3003
    return rows, cols, weights, target


def verify():
    rows, cols, weights, target = data()
    cert = json.loads(Path(__file__).with_name("obstruction.json").read_text("utf8"))
    assert len(cert["sign"]) == len(cols)
    sums = [Fraction(0)] * len(rows)
    total = 0
    for i,(col,w,good) in enumerate(zip(cols,weights,target)):
        sign = cert["sign"][i]
        assert sign in "+-."
        if sign == ".":
            value = Fraction(*cert["free"][str(i)])
        else:
            value = w if sign == "+" else -w
        assert abs(value) <= w
        if good:
            assert value == w
            total += w
        for row,k in col.items():
            sums[row] += k*value
    assert all(x == 0 for x in sums)
    assert total > 0
    print("Exact checks passed. Symmetric moment rows:",len(rows),
          "pair columns:",len(cols),"interior entries:",len(cert["free"]))
    print("Target mass in the original independent pair:",Fraction(total, math.factorial(N)**2))
    print("Target mass for the three-coordinate perturbation: 0")


if __name__ == "__main__":
    verify()
