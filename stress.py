"""Finite stress tests of the comparison and first-crossing lemmas.

Run alongside verify.py, or import run() and supply the selector triples.
No table, primality, averaging or selection routine from verify.py is used.
"""
from collections import Counter
from fractions import Fraction
from math import prod


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def run(triples):
    x = 40000
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23)
    # m <= 2*phi(m)^2 by multiplying the prime-power inequalities.
    # Thus m cannot contain ten distinct primes when phi(m) <= x.
    check(prod(small)*29 > 2*x*x, "primorial bound")
    stop = x*prod(small) // prod(p-1 for p in small)
    phi, largest = list(range(stop+1)), [1]*(stop+1)
    for p in range(2, stop+1):
        if phi[p] == p:
            for n in range(p, stop+1, p):
                phi[n] -= phi[n]//p
                largest[n] = p
    least = {}
    for m in range(1, stop+1):
        if phi[m] <= x:
            least.setdefault(phi[m], m)
    print(f"phi arguments through {stop}, {len(least)} distinct values <= {x}")
    total = Counter()
    for y, limit in ((3, 8), (7, 60), (19, 216), (47, 1024),
                     (257, 1024), (257, x)):
        table, state = {}, {}
        for m in range(1, stop+1):
            if largest[m] <= y and phi[m] <= limit:
                table.setdefault(phi[m], m)
        counts = Counter()
        for v, m in least.items():
            a = m
            while largest[a] > y:
                a //= largest[a]
            d = phi[a]
            if d <= limit:
                check(table[d] == a, "smooth minimum")
                state[v] = d
                continue
            counts["stars"] += 1
            state[v] = 0
            rest, prefix = a, 1
            for p in range(2, y+1):
                if rest % p:
                    continue
                power = 1
                while rest % p == 0:
                    rest //= p
                    power *= p
                after = phi[prefix*power]
                if after > limit:
                    z = phi[prefix]*phi[p if p != 2 else 4]
                    while z <= limit:
                        z *= p
                    candidate = after
                    while candidate > z:
                        candidate //= p
                    check(candidate == z and v % after == 0
                          and v//after in least, "crossing")
                    break
                prefix *= power
            else:
                raise ArithmeticError("missing crossing")
        for t in sorted(set(range(2, 20)) | {t for t, j, w in triples}):
            h = {j: Fraction(a, table[t*j]) for j, a in table.items()
                 if t*j in table}
            anchors = [j for tt, j, w in triples if tt == t and (j == 0 or j in h)]
            for v, k in state.items():
                if k == 0 or k % t or k//t not in h:
                    continue
                c, u = k//t, v//t
                check(v == t*u and u in least, "projection")
                d = state[u]
                counts["tests"] += 1
                if d in h:
                    ratio = Fraction(least[u], least[v])
                    check(h[d] <= ratio <= h[c], "two-sided comparison")
                    if h[d] == h[c]:
                        counts["equal"] += 1
                        check(d == c, "tie")
                    else:
                        counts["strict"] += 1
                else:
                    counts["outside"] += 1
                for j in anchors:
                    if not j or c == j or h[c] < h[j]:
                        check(not j or d == j or d not in h or h[d] < h[j],
                              "selector implication")
                        counts["projected"] += 1
        print(f"y={y} D={limit} {dict(counts)}")
        total.update(counts)
    print(f"OK   {dict(total)}")


if __name__ == "__main__":
    import json
    from pathlib import Path
    path = Path(__file__).resolve().parent / "certificates" / "weights.json"
    run(json.loads(path.read_text(encoding="utf-8")))
