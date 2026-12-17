"""Regenerate the rational logarithm bounds in EarlyTwo.lean."""

from fractions import Fraction
from math import factorial


def covers(q, edge):
    y = Fraction(q, 100000)
    return 91 <= edge * sum(y**i / factorial(i) for i in range(12))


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
    values = [str(quote(e)) for e in range(90, 20, -1)]
    print(",\n     ".join(",".join(values[j:j+10]) for j in range(0, 70, 10)))
