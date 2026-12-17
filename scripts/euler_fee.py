"""Generate Legendre/EulerFeeData.lean: knot tables for the Euler-scale sieve fee.

The fee E(s) for precision s (1/320 of the ratio log D / log z) is stored
through Psi = w * E on unit cells, where the weight w(n) = n for n <= M and
grows by the factor (M+1)/M per unit beyond M. Every cell must satisfy

    Psi(n) - Psi(n+1) >= (w(n+1) - w(n)) * E_other(n - 320 - 1/128),

with the lower fee equal to 1 below 640. Values are rounded up, then every
cell is checked again in exact integer arithmetic. Lean re-checks the same
inequalities. Run `python3 scripts/euler_fee.py > Legendre/EulerFeeData.lean`.
"""
import math, sys

M, U, W = 1920, 9, 320
T, L, DEN = U * W, 2 * W, 128
S, SW = 10**12, 10**6          # scale of Psi values and of weights
G = math.exp(0.5772156649015329)


def weights():
    w = [0] * (T + 1)
    for n in range(1, T + 1):
        w[n] = n * SW if n <= M else -(-w[n - 1] * (M + 1) // M)
    return w


def linear_sieve(h=1e-3, top=40.0):
    """Rosser-Iwaniec F, f on a grid: (uF)' = f(u-1), (uf)' = F(u-1). Starting values only."""
    n = int(top / h)
    F, f = [0.0] * (n + 1), [0.0] * (n + 1)
    for i in range(1, n + 1):
        u = i * h
        if u <= 3: F[i] = 2 * G / u
        if 2 < u <= 4: f[i] = 2 * G * math.log(u - 1) / u
    m = int(round(1 / h))
    for i in range(int(3 / h) + 1, n + 1):
        u, j = i * h, i - m
        F[i] = ((u - h) * F[i - 1] + h * (f[j] + f[j - 1]) / 2) / u
        if u > 4: f[i] = ((u - h) * f[i - 1] + h * (F[j] + F[j - 1]) / 2) / u
    return lambda u: F[min(int(round(u / h)), n)] - 1, lambda u: 1 - f[min(int(round(u / h)), n)] if u > 2 else 1.0


def tables():
    w = weights()
    Ep0, Em0 = linear_sieve()
    th, r = (W - 1) / W, (M + 1) / M
    Pp = [w[n] * Ep0(n / W) for n in range(T + 1)]
    Pm = [w[n] * Em0(n / W) for n in range(T + 1)]
    def E(P, m, lower):  # E at m - 1/128 from float table P
        if lower and m <= L: return 1.0
        v = (P[m - 1] + (DEN - 1) * P[m]) / (w[m - 1] + (DEN - 1) * w[m])
        return min(1.0, v) if lower else v
    for _ in range(400):  # float fixed point; the tail beyond T is w(T) C th^n r^(n-T)
        need = 0.0
        for n in range(T, T + W):
            dw, base = w[T] * r**(n - T) * (r - 1), w[T] * r**(n - T) * th**n * (1 - r * th)
            need = max(need, dw * E(Pm, n - W, True) / base, dw * E(Pp, n - W, False) / base)
        C = max(need, max(Pp[T], Pm[T]) / (w[T] * th**T))
        Pp[T] = Pm[T] = w[T] * C * th**T
        for n in range(T - 1, -1, -1):
            dw, m = w[n + 1] - w[n], n - W
            Pp[n] = Pp[n + 1] + dw * (1.0 if m <= L else E(Pm, m, True))
            if n >= L: Pm[n] = Pm[n + 1] + dw * E(Pp, m, False)
    Ip = [math.ceil(x * S * (1 + 1e-9)) + 1 for x in Pp]
    Im = [math.ceil(x * S * (1 + 1e-9)) + 1 if n >= L else 0 for n, x in enumerate(Pm)]
    Ip[T] = Im[T] = max(Ip[T], Im[T])
    def num(I, m): return I[m - 1] + (DEN - 1) * I[m], w[m - 1] + (DEN - 1) * w[m]
    settle(w, Ip, Im, num)
    while not junction(w, Ip, Im):  # raise the tail until the cells beyond T hold
        Ip[T] = Im[T] = Ip[T] + Ip[T] // 10**5 + 1
        settle(w, Ip, Im, num)
    return w, Ip, Im


def junction(w, Ip, Im):
    from fractions import Fraction as Fr
    r, th = Fr(M + 1, M), Fr(W - 1, W)
    for n in range(T, T + W + 1):
        lhs = Ip[T] * (r * th)**(n - T) * (1 - r * th)
        dw, m = w[T] * r**(n - T) * (r - 1), n - W
        for Io, lower in ((Im, True), (Ip, False)):
            e = Fr(Io[m - 1] + (DEN - 1) * Io[m], w[m - 1] + (DEN - 1) * w[m])
            if lower and m <= L: e = Fr(S)
            elif lower: e = min(Fr(S), e)
            if lhs < dw * e: return False
    return True


def settle(w, Ip, Im, num):
    while True:  # exact integer fixed point, rounding every increment up
        changed = False
        for n in range(T - 1, -1, -1):
            dw, m = w[n + 1] - w[n], n - W
            if m <= L: inc = dw * S
            else:
                p, q = num(Im, m); inc = -(-dw * min(S * q, p) // q)
            if Ip[n + 1] + inc > Ip[n]: Ip[n], changed = Ip[n + 1] + inc, True
            if n >= L:
                p, q = num(Ip, m); inc = -(-dw * p // q)
                if Im[n + 1] + inc > Im[n]: Im[n], changed = Im[n + 1] + inc, True
        if not changed: return


def check(w, Ip, Im):
    from fractions import Fraction as Fr
    r, th = Fr(M + 1, M), Fr(W - 1, W)
    def wq(n): return Fr(w[n]) if n <= T else w[T] * r**(n - T)
    def Pq(I, n): return Fr(I[n]) if n <= T else I[T] * (r * th)**(n - T)
    for n in range(T + W + 1):
        dw, m = wq(n + 1) - wq(n), n - W
        for lower in (False, True):
            if lower and n < L: continue
            I, Io = (Im, Ip) if lower else (Ip, Im)
            lhs = Pq(I, n) - Pq(I, n + 1)
            if not lower and m <= L: rhs = dw * S
            else:
                e = (Pq(Io, m - 1) + (DEN - 1) * Pq(Io, m)) / (wq(m - 1) + (DEN - 1) * wq(m))
                rhs = dw * (min(Fr(S), e) if not lower else e)
            assert lhs >= rhs, (n, lower)
    assert 1 - r * th >= (r - 1) * th**(-(W + 1))  # every cell beyond T + 320


def main():
    w, Ip, Im = tables()
    check(w, Ip, Im)
    row = lambda xs: ",\n  ".join(",".join(map(str, xs[i:i + 8])) for i in range(0, len(xs), 8))
    print("/-! Generated by `python3 scripts/euler_fee.py`. Do not edit by hand. -/\n")
    print("namespace Legendre.EulerSieve\n")
    print("set_option maxRecDepth 100000 in")
    print(f"/-- Upper fee knots: Psi(n) * 10^12 for n = 0..{T}, where Psi = w * E. -/")
    print("@[irreducible]")
    print(f"def plusKnots : List Nat := [\n  {row(Ip)}]\n")
    print("set_option maxRecDepth 100000 in")
    print(f"/-- Lower fee knots for n = 0..{T}; entries below {L} are unused. -/")
    print("@[irreducible]")
    print(f"def minusKnots : List Nat := [\n  {row(Im)}]\n")
    print("end Legendre.EulerSieve")
    print(f"upper(1333)={Ip[1333]/S/w[1333]:.7f} lower(1333)={Im[1333]/S/w[1333]:.7f}", file=sys.stderr)


if __name__ == "__main__":
    main()
