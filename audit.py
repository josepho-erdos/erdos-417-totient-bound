"""Second check of the finite certificate.  Python 3.9+, no dependencies.

Only the JSON data are read. The parameters are specified independently.
The finite smooth-state sums here use exact common denominators. A direct
Euler sieve also checks the least-inverse calculation on initial segments.
"""
from fractions import Fraction as F
from math import isqrt, lcm, prod
import json
from pathlib import Path

Y, D, N = 257, 10**9, 100000
Q, ALPHA = 10**6, 154625
CERT = json.loads((Path(__file__).resolve().parent / "certificates" / "weights.json").read_text(encoding="utf-8"))


def check(ok, text):
    if not ok:
        raise ArithmeticError(text)


def trial_primes(n):
    return [p for p in range(2, n+1)
            if all(p % q for q in range(2, isqrt(p)+1))]


def sieve_check(y, bound, inv):
    small = trial_primes(y)
    m = bound * prod(small) // prod(p-1 for p in small)
    phi, largest = list(range(m+1)), [1]*(m+1)
    for p in range(2, m+1):
        if phi[p] == p:
            for j in range(p, m+1, p):
                phi[j] -= phi[j] // p
                largest[j] = p
    brute = {}
    for a in range(1, m+1):
        if largest[a] <= y and phi[a] <= bound:
            brute.setdefault(phi[a], a)
    check(brute == {d: a for d, a in inv.items() if d <= bound}, "sieve mismatch")
    print(f"PASS   Euler sieve   y={y}, d<={bound}, a<={m}, states={len(brute)}")


def power_bound(p, n):
    z = 1
    while z*p <= n:
        z *= p
    return z


def enumerate_inverse():
    primes = trial_primes(Y)
    # Every Y-smooth d <= D divides L.
    L = prod(power_bound(p, D) for p in primes)
    check(L % max(primes) == 0, "invalid multiplier")
    inv, crossing = {1: 1}, F(0)
    for p in primes:
        # Process the old keys in descending order. Every nontrivial
        # transition lands strictly above its source, so no p is reused.
        grouped = {}
        for d in sorted(inv, reverse=True):
            a = inv[d]
            exponent = 2 if p == 2 else 1
            while True:
                power = p**exponent
                factor = (p-1)*p**(exponent-1)
                if factor > D//d:
                    grouped[factor] = grouped.get(factor, 0) + L//d
                    break
                z = d * factor
                inv[z] = min(inv.get(z, power*a), power*a)
                exponent += 1
        for factor, mass in grouped.items():
            crossing += F(mass*p, L*factor*(p-1))
        if p in (3, 7, 43, Y):
            sieve_check(p, min(20000, D), inv)
    return inv, crossing, L


def audit():
    inv, B, L = enumerate_inverse()
    check(len(inv) == 283995 and len(CERT) == 50, "wrong problem size")
    # H is divisible by every a(d), by 10^6 * t, and by Q.
    max_a = max(inv.values())
    H = lcm(Q, 10**6*lcm(*(t for t, c, k in CERT)),
            prod(power_bound(p, max_a) for p in trial_primes(Y)))
    groups = {}
    for t, c, k in CERT:
        check(t >= 2 and k > 0, "invalid coefficient")
        groups.setdefault(t, []).append((c, inv.get(c, 0), inv.get(t*c, 0), k))
        if c:
            check(c in inv and t*c in inv, "invalid comparison index")
    fee = sum(F(k, t*10**6) for t, c, k in CERT)
    alpha = F(ALPHA, Q)
    step = H // 10**6
    constant = H - H*ALPHA//Q
    residual = 0
    positive = 0
    for d, a in inv.items():
        check(L % d == H % a == 0, "denominator mismatch")
        r = constant - d*(H//a)
        # Recompute the positive and negative contributions for this d
        # separately, without mutating any other row of the certificate.
        for t, weights in groups.items():
            b = inv.get(t*d)
            pre = inv.get(d//t) if d % t == 0 else None
            for c, u, v, k in weights:
                if not b or not c or (u*b > v*a) or d == c:
                    r += (step//t)*k
                if pre and (not c or (u*a > v*pre) or c*t == d):
                    r -= step*k
        if r > 0:
            positive += 1
            residual += r * (L//d)
    residual = F(residual, H*L)
    # Different primality test and finer upward rounding than verify.py.
    scale = 10**25
    tail = F(1, N-1)
    tail += F(sum((scale-1)//(p-1)**2 + 1 for p in trial_primes(N) if p > Y), scale)
    total = alpha + residual + (1-alpha+fee)*B + tail
    checks = [
        ("sum w/t", fee, 154624748493262276),
        ("B", B, 610328818840238),
        ("residual", residual, 1999028971844092),
        ("prime tail", tail, 594215811250371),
        ("total", total, 157828573448432891),
    ]
    for name, value, limit in checks:
        check(0 <= value <= F(limit, 10**18), "wrong bound for "+name)
        print(f"PASS   {name:12} <= {limit}/10^18")
    check(total < F(3, 19), "loss bound failed")
    check(1/(1-total) < F(1187406707,10**9), "decimal bound failed")
    print(f"OK   {len(inv)} states, {positive} positive exact residuals, ratio < 19/16.")


if __name__ == "__main__":
    audit()
