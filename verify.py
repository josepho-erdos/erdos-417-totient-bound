"""Integer certificate for the proposed bound in Erdos problem 417.

Run with Python 3.9+ (standard library only).  All division in this
file is integer division.  The analytic hypotheses are in the note.
"""
import json
from math import isqrt
from pathlib import Path

Y, D, N = 257, 10**9, 10**5
Q = 10**18                    # all upper bounds are in units of 1/Q
UNIT = Q // 10**6
ALPHA = 154625 * UNIT


# (t, c, weight in millionths). c=0 selects every state.
def weights():
    path = Path(__file__).resolve().parent / "certificates" / "weights.json"
    values = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(values, list) or len(values) != 50:
        raise ValueError("Expected 50 selector triples")
    for row in values:
        if not isinstance(row, list) or len(row) != 3 or any(type(x) is not int for x in row):
            raise ValueError("Expected triples of integers")
    return values



def up(n, d):
    """Ceiling of n/d for positive d, without using floating point."""
    return -(-n // d)


def primes(n):
    sieve = bytearray(b'\x01') * (n + 1)
    for p in range(2, n + 1):
        if sieve[p]:
            yield p
            if p <= isqrt(n):
                for i in range(p*p, n + 1, p):
                    sieve[i] = 0


def states(y, limit):
    """Return the least y-smooth inverse for each d <= limit, and Q*B rounded up."""
    inverse = {1: 1}
    crossing = 0
    for p in primes(y):
        new = inverse.copy()    # a does not use p
        for d, a in inverse.items():
            power = p if p != 2 else 4  # an isolated factor 2 cannot be minimal
            z = d * (power - power // p)
            while z <= limit:
                if z not in new or a * power < new[z]:
                    new[z] = a * power
                power *= p
                z *= p
            # First exponent at which this prefix crosses the limit.
            # Sum the geometric tail 1/z + 1/(zp) + ... .
            crossing += up(Q*p, (p-1)*z)
        inverse = new
    return inverse, crossing


def certificate(inverse, cert):
    """Upper bound the sum of positive residuals divided by d, and sum w/t."""
    base = {d: up(Q*(a-d), a) - ALPHA for d, a in inverse.items()}
    cost = 0
    for t, c, k in cert:
        if t < 2 or k <= 0 or (c and (c not in inverse or t*c not in inverse)):
            raise ValueError("Invalid selector")
        w = k * UNIT
        fee = up(w, t)
        cost += fee
        for d, a in inverse.items():
            b = inverse.get(t*d)
            # If t*d is outside the finite table, the selector accepts d.
            # For a nontrivial selector compare a(d)/a(td) with a(c)/a(tc).
            if b is None or c == 0 or d == c or a*inverse[t*c] < b*inverse[c]:
                base[d] += fee
                if b is not None:
                    base[t*d] -= w
    residual = sum(up(v, d) for d, v in base.items() if v > 0)
    return residual, cost


def dec(n):
    return f"{n//Q}.{n%Q:018d}"


def main():
    cert = weights()
    inv, crossing = states(Y, D)
    residual, cost = certificate(inv, cert)
    # Sum over primes up to N, then bound the remaining integers by an integral.
    prime_tail = sum(up(Q, (p-1)**2) for p in primes(N) if p > Y) + up(Q, N-1)
    error = up((Q - ALPHA + cost) * crossing, Q)
    loss = ALPHA + residual + error + prime_tail
    print(f"y={Y}  D={D}  N={N}  states={len(inv)}  selectors={len(cert)}")
    for label, value in [("alpha", ALPHA), ("sum w/t", cost), ("B", crossing),
                         ("residual", residual), ("crossing loss", error),
                         ("prime tail", prime_tail), ("total loss", loss)]:
        print(f"{label:16} <= {dec(value)}")
    if 19 * loss >= 3 * Q:
        raise ArithmeticError("The loss bound must be strictly below 3/19")
    if 10**9 * Q >= 1187406707 * (Q - loss):
        raise ArithmeticError("The published decimal upper bound was not met")
    print("19 * loss_numerator =", 19 * loss, "<", 3 * Q, "= 3 * Q")
    print("ratio            <=", dec(up(Q*Q, Q-loss)))
    print("OK   Numerical certificate for limsup V(x)/V'(x) < 19/16.")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        raise SystemExit(f"FAIL / FALLO   {exc}") from exc
