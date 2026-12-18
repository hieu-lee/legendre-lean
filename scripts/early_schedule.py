"""Regenerate and check the slice schedule in EarlyTwo.lean.

The script mirrors the exact rational arithmetic of the certificates
`quote_test`, `boxes` and `prices`, chooses each slice's frequency margin
and sieve precision, and prints the data blocks and constants used by the
Lean file. Run `python3 scripts/early_schedule.py` from the repository root.
"""

from fractions import Fraction as Fr
from functools import lru_cache
from math import ceil, factorial, isqrt, log
from pathlib import Path
import re
import sys

# Base index, top weight exponent, sieving exponent and number of slices.
T0, K0, B0, N = (int(v) for v in sys.argv[1:5]) if len(sys.argv) > 4 else (1413, 1317, 336, 300)
TQ = T0 // 31 + 3  # length of each block of indices between margin increments
SLOW = 1304  # precision of the interval sieve in `lower`
EULER = 7  # reserve of the Euler-scale aggregate sieve at k = K0, see `euler`, `level` and `euler_ready` in EarlyTwo.lean
PREC = 5  # digits of the rational quotes and of the price


def fee_tables():
    text = Path(__file__).resolve().parent.parent.joinpath("Legendre/LinearProfile.lean").read_text()
    neg, pos = re.search(r"if neg then\s*\[(.*?)\]\s*else\s*\[(.*?)\]", text, re.S).groups()
    parse = lambda s: [int(v.replace("_", "")) for v in re.findall(r"[0-9_]+", s)]
    return parse(neg), parse(pos)


NEG, POS = fee_tables()


def knot(neg, i):
    i = max(i - 16, 0)
    rows = NEG if neg else POS
    row = rows[i // 9] if i // 9 < len(rows) else 0
    return row // 10 ** (10 * (i % 9)) % 10**10


def width(s):
    return 50 * max(s, 1) - 1


def bottom(s):
    return 10**9 * 320 ** (s - 2560) if s >= 2560 else 40 * width(s) * 10**9


def side(neg, i, off):
    if not neg and i < 48:
        return 10**9
    return knot(not neg, max(i - off, 0))


def top(neg, s):
    if s >= 2560:
        return 10000 * 319 ** (s - 2560)
    if neg and s < 640:
        return bottom(s)
    if s < 320:
        return 40 * (15999 * knot(False, 16) + 50 * (320 - s) * 10**9)
    i, m = divmod(s, 20)
    return 40 * width(20 * (i + 1)) * knot(neg, i + 1) + 50 * (20 - m) * (
        (21 - m) * side(neg, i, 16) + (19 + m) * side(neg, i, 15))


@lru_cache(maxsize=None)
def fine_fee(neg, s):
    return Fr(top(neg, s), bottom(s))


def edge(j):
    return K0 - (K0 - B0) * j // N


def upper(j):
    return min(K0, edge(j) + 1)


COST = 10 * (B0 + 1) + 2
# The lower bound and the slices use the Euler-scale sieve with Schoenfeld's
# Mertens product (slack 1/8), whose reserve EULER covers (1/8)(1923/320)log(2l).
assert 1 / 8 * 1923 / 320 * log(2 * (B0 + 1)) + 2 <= EULER
W0 = 429 // isqrt(T0 + 1) + 1
BASE = T0 + TQ
ACC = 7 * W0 * (BASE + 2049) * (BASE + 1) ** 2 * BASE
MASS = Fr(int(Fr(656, 1000) * Fr(T0, B0 + 1) * 10), 10)


def exp_series(q):
    return sum(q**i / factorial(i) for i in range(12))


@lru_cache(maxsize=None)
def quote(e):
    lo, hi = 0, 400000
    target = Fr(K0, e)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if exp_series(Fr(mid, 10**PREC)) >= target:
            hi = mid
        else:
            lo = mid
    return hi


def toll(j):
    e = edge(j + 1)
    return Fr(quote(e), 10**PREC) - 1 + Fr(e + 1, K0) + Fr(12 * (K0 - e), 5 * K0 * e)


def box(j, h, s):
    u = upper(j) * 3200
    v = (EULER + 1) * 3200 + COST * s
    m = (6 * (h - 9) + 4) * 3200
    first = 3 * u + 4 * v + m <= 4 * T0 * 3200 and u + 2 * h * 3200 <= T0 * 3200
    second = 3 * v + 4 * u + m <= 4 * T0 * 3200 and v + 2 * h * 3200 <= T0 * 3200
    return first or second


def best_steps(j, h):
    lo, hi = 1, 1
    while box(j, h, hi * 2):
        hi *= 2
    hi *= 2
    if not box(j, h, 2):
        return None
    lo = 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if box(j, h, mid):
            lo = mid
        else:
            hi = mid
    return lo


def sigma(h):
    return 10 * 2**h // ACC


def slack(j, h):
    return Fr(K0 - edge(j + 1), K0) / (sigma(h) * MASS)


def schedule():
    margins, steps = [], []
    for j in range(N):
        mass = float(toll(j) - (toll(j - 1) if j else 0))
        best = None
        for h in range(40, 120):
            s = best_steps(j, h)
            if s is None or sigma(h) == 0:
                continue
            value = (1 + float(fine_fee(False, s))) * mass + float(slack(j, h))
            if best is None or value < best[0]:
                best = (value, h, s)
        margins.append(best[1])
        steps.append(best[2])
    for j in range(1, N):  # the rates must decrease along the slices
        steps[j] = max(steps[j], steps[j - 1])
        if not box(j, margins[j], steps[j]):  # re-pick the margin for the raised precision
            fits = [h for h in range(40, 120) if sigma(h) and box(j, h, steps[j])]
            margins[j] = min(fits, key=lambda h: slack(j, h))
    return margins, steps


def main():
    margins, steps = schedule()
    assert all(box(j, margins[j], steps[j]) for j in range(N))
    assert all(ACC <= 10 * 2 ** margins[j] and 40 <= margins[j] for j in range(N))
    rate = [1 + fine_fee(False, s) for s in steps]
    assert all(rate[j] >= rate[j + 1] for j in range(N - 1))
    tolls = [toll(j) for j in range(N)]
    slacks = [slack(j, margins[j]) for j in range(N)]
    last = N - 1
    price = rate[last] * tolls[last] + sum((rate[j] - rate[j + 1]) * tolls[j] for j in range(last))
    price += sum(slacks)
    dq = ceil(price * 10**PREC)
    # `lower` runs the interval sieve at level 2^level(k, SLOW) and keeps k/40 bits
    # to bring the floor errors below M/200000, inside the 1/2048 fee margin.
    slow = SLOW
    assert EULER + (slow + 2559) // 2560 + (B0 + 1) * slow // 320 + K0 // 40 <= T0
    # The level must fit at every t >= T0, not only at k = K0: check the slope and
    # the indices where the floors are tight (EarlyTwo.lower checks t < 1900 in the kernel).
    assert B0 * slow / 320 + EULER + K0 / 40 < T0
    for t in range(T0, 20 * T0):
        k = K0 * t // T0
        l = (B0 * k + K0 - 1) // K0
        assert EULER * k // K0 + (slow + 2559) // 2560 + l * slow // 320 + k // 40 <= t, t
    # `lower` certifies LQ0/10^6 <= 1 - fine_fee true slow and loses M/500000 to repeated factors.
    lq0 = int((1 - fine_fee(True, slow)) * 10**6)
    assert Fr(lq0, 10**6) + Fr(1, 200000) <= 1 - Fr(2047, 2048) * fine_fee(True, slow)
    lq = lq0 - 2
    tau = 3 - Fr(2 * T0 * (T0 + 1), T0 * (K0 - 1) + 1)
    taun = int(tau * 10**6)  # taun*k <= 10^6*(3k - 2(t+1)) for every t >= T0
    bq = ceil(Fr(dq, 10**PREC) * Fr(10**6, taun) * 10**6)
    assert lq > bq
    gc = ceil(Fr(10**6, lq - bq))
    cx = ceil(gc / MASS)
    cx += cx % 2  # the full window halves the segment constant exactly
    print(f"T0={T0} K0={K0} B0={B0} N={N} TQ={TQ} BASE={BASE} W0={W0} ACC={ACC}")
    print(f"COST={COST} MASS={MASS} slow={slow}")
    print(f"price={float(price):.6f} DQ={dq} LQ0={lq0} LQ={lq}")
    print(f"tau*10^6={taun} BQ={bq} GC={gc} segment={cx} window={cx // 2}")
    rows = lambda xs: ",\n     ".join(",".join(map(str, xs[i:i + 10])) for i in range(0, len(xs), 10))
    print("quotes:\n     " + rows([quote(edge(j + 1)) for j in range(N)]))
    print("margins:\n     " + rows(margins))
    print("steps:\n     " + rows(steps))


if __name__ == "__main__":
    main()
