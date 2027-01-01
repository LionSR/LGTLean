#!/usr/bin/env python3
"""Cross-check the band formulas and the integer compressor.

    python seventh_casimir_check.py --max-label 6  # add numpy and python-flint
    python seventh_casimir_check.py --samples 150  # standard library only
    python seventh_casimir_check.py --bench 1000 1000000

Exact polynomial comparisons include every root at once. The tests of
compressed states use a sufficient coefficient error test from
PositiveExpansion, in exact arithmetic. The benchmarks use equal labels.
"""
import argparse
from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd
from random import Random
from statistics import median
from time import perf_counter

from seventh_casimir_band import Chain, clog, dot


def check_cost(c, result):
    if c.size == 1:
        assert result.values == (1,) and result.sites == 0
        return
    n = c.size-2
    j, w, k = result.center, result.radius, result.margin
    q = clog(7, n+1)
    assert result.probes <= (c.size-2).bit_length()
    assert result.largest <= max(2*q+2, 3*k+2)
    blocks = range(max(0, j-w-1)//(k+1), min(n, j+w)//(k+1) + 1)
    sites = sum(min(n, b*(k+1)+2*k) - max(0, b*(k+1)-k) + 2 for b in blocks)
    assert sites <= 6*(w+1+k)
    assert sites <= result.sites <= result.probes*min(c.size, 2*q+2) + sites
    assert result.first == max(0, j-w-1)
    assert len(result.values) == min(c.size, j+w+2) - result.first
    assert max(map(abs, result.values)) <= result.ceiling


def check_rounding(c, bits, z):
    r = c.compress(bits)
    check_cost(c, r)
    assert r.first + len(r.values) <= c.size
    assert abs(r.center - max(range(c.size), key=lambda i: abs(z[i]))) <= 1
    # With both sequences normalized to unit total weight the relative
    # mean-square error is sum(a_i^2/z_i) * sum(z_i) / sum(a_i)^2 - 1.
    # Round the summands *up* at a common scale to bound it rigorously.
    mass = sum(map(abs, z))
    total = sum(map(abs, r.values))
    assert total > 0
    upper = 0
    for i, a in enumerate(r.values, r.first):
        assert a*z[i] >= 0
        upper += ((a*a*mass << bits) + abs(z[i])-1)//abs(z[i])
    assert upper <= ((1 << bits)+1)*total**2, (c, bits)
    return (upper-total*total*(1 << bits))/total**2


def compare(c, old):
    from flint import fmpq, fmpq_poly, fmpz_mat

    n = len(old)
    assert c.size == n
    rows = [[a*c.scale for a in row] for row in old]
    assert all(a.denominator == 1 for row in rows for a in row)
    matrix = fmpz_mat([[int(a) for a in row] for row in rows])
    p = matrix.charpoly()
    assert p == c.polynomial()
    assert all(c.evaluate(z) == p(z) for z in (-111, 0, 11))
    assert all(c.evaluate(42, m) == int(p(42)) % m for m in (1, 12, 32749))
    poly, x, y = c.algebraic_states()
    assert poly == fmpq_poly(p)
    X = fmpq_poly([0, 1])
    assert (dot(x, y)-1) % poly == 0
    for i in range(n):
        assert (sum(x[j]*matrix[i, j] for j in range(n)) - X*x[i]) % poly == 0
        assert (sum(y[j]*matrix[j, i] for j in range(n)) - X*y[i]) % poly == 0
    u, v = c.state(0)
    z = c.zero()
    assert gcd(*z) == 1
    for i, a in enumerate(z):
        assert a*u[0] == u[i]*z[0] and a*(-1)**i > 0
        assert x[i](0) == fmpq(u[i].numerator, u[i].denominator)
        assert y[i](0) == fmpq(v[i].numerator, v[i].denominator)
    for bits in (1, 20, 80):
        check_rounding(c, bits, z)


def survey(bound):
    import seventh_casimir as legacy

    counts = Counter()
    reversed_count = 0
    for labels in combinations_with_replacement(product(range(1, bound+1), repeat=2), 3):
        p, q = zip(*labels)
        d = sum(p)-sum(q)
        if d < 0 or d % 3:
            continue
        rows = legacy.CT(p, q)
        try:
            c = Chain.from_labels(p, q)
        except ValueError:
            assert not rows
            continue
        compare(c, rows)
        assert c.polynomial() == Chain.from_labels(q, p).polynomial()
        counts[c.size] += 1
        reversed_count += c.probe != 0
    print(f"{sum(counts.values())} sectors, {sum(k*v for k, v in counts.items())} levels, "
          f"{reversed_count} reversed endpoints, dimensions {dict(sorted(counts.items()))}")


def sample(count):
    rng = Random(240719181)

    def triple(bound):
        return tuple(rng.sample([0, rng.randrange(bound), rng.randrange(bound)], 3))

    worst = 0
    for i in range(count):
        bound = (1, 3, 1000, 10**30)[i % 4]
        c = Chain(triple(bound), triple(bound), rng.randrange(bound), rng.randrange(1, 385))
        z = c.zero(primitive=False)
        for j in range(c.size-1):
            a, b, u, v = c.zero_row(j)
            assert (a*abs(z[j-1]) + b*abs(z[j]) ==
                    u*abs(z[j+1]) + (v*abs(z[j+2]) if v else 0))
        for bits in (1, 7, 20, 80):
            worst = max(worst, check_rounding(c, bits, z))
    print(f"{count} chains, {4*count} integer approximations, "
          f"max fraction of error budget used by the coefficient test {worst:.5g}")


def benchmark(size, bits):
    c = Chain.from_labels((size-1,)*3, (size-1,)*3)
    times = []
    for _ in range(5):
        start = perf_counter()
        r = c.compress(bits)
        times.append(perf_counter() - start)
        check_cost(c, r)
    print(f"d={size} bits={bits} median={median(times):.4g}s sites={r.sites} "
          f"largest={r.largest} retained={len(r.values)} "
          f"nonzero={sum(a != 0 for a in r.values)} "
          f"max_bits={max(a.bit_length() for a in r.values)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--max-label", type=int)
    parser.add_argument("--samples", type=int)
    parser.add_argument("--bench", type=int, nargs="+")
    parser.add_argument("--bits", type=int, default=20)
    args = parser.parse_args()
    if args.max_label:
        survey(args.max_label)
    if args.samples:
        sample(args.samples)
    if args.bench:
        for size in args.bench:
            benchmark(size, args.bits)
    if not (args.max_label or args.samples or args.bench):
        parser.print_help()
