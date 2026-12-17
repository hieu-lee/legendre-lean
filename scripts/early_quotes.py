"""Regenerate the rational logarithm bounds in EarlyTwo.lean."""

from fractions import Fraction
from math import factorial


TOP = 5372
BOTTOM = 1264
SLICES = 220


def covers(q, edge):
    y = Fraction(q, 100000)
    return TOP <= edge * sum(y**i / factorial(i) for i in range(12))


def quote(edge):
    lo, hi = 0, 200000
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if covers(mid, edge):
            hi = mid
        else:
            lo = mid
    assert covers(hi, edge)
    return hi


if __name__ == "__main__":
    edges = [TOP - (TOP - BOTTOM) * j // SLICES for j in range(1, SLICES + 1)]
    values = [str(quote(e)) for e in edges]
    print(",\n     ".join(",".join(values[j:j+10]) for j in range(0, SLICES, 10)))
