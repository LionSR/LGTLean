"""Numerical checks for the proposals on arXiv:2505.18143 in docs/conjectures/dynamics_candidates.md.

First: the connected components of the moves of the source against its binomial formula, and the
growth rates. Second: the positions of the clusters in the uniform measure on all configurations.
"""

from math import comb, log, sqrt

PHI = (1 + sqrt(5)) / 2
ETA = 1.2207440846  # the root of eta^4 = eta + 1


def components(n):
    """Sizes of the components for `n` atoms, with two atoms in the ground state at each end."""
    states = [s for s in range(1 << n) if not s & (s >> 1)]

    def moves(state):
        e = state << 2
        for i in range(2, n + 2):
            near = (e >> (i - 1)) & 1 or (e >> (i + 1)) & 1
            if not near and (e >> (i - 2)) & 1 != (e >> (i + 2)) & 1:
                yield (e ^ (1 << i)) >> 2

    seen, sizes = set(), []
    for start in states:
        if start in seen:
            continue
        seen.add(start)
        stack, size = [start], 0
        while stack:
            state = stack.pop()
            size += 1
            for other in moves(state):
                if other not in seen:
                    seen.add(other)
                    stack.append(other)
        sizes.append(size)
    return sizes


def fragments(n):
    """Pairs (size, multiplicity) from the formula of the source."""
    for q in range((n + 5) // 3 + 1):
        for r in range((n + 5 - 3 * q) // 4 + 1):
            rest = n + 5 - 3 * q - 4 * r
            if q + r > 0 and rest % 2 == 0:
                k = rest // 2
                yield comb(k + 2 * (q + r) - 2, k), comb(q + r, q)


def block(length, slots):
    """Weight of a block with a core of 3 or 4 sites and pairs distributed over 1 or 2 slots."""
    ways = 0
    for core in (3, 4):
        if length >= core and (length - core) % 2 == 0:
            ways += (length - core) // 2 + 1 if slots == 2 else 1
    return ways * PHI**-length


def positions(n, ks):
    """For each k: P(more than k clusters), mean and rms of the end of the k-th block."""
    total = n + 5
    w = [block(l, 2) for l in range(total + 1)]
    v = [block(l, 1) for l in range(total + 1)]
    z = [0.0] * (total + 1)
    for t in range(1, total + 1):
        z[t] = v[t] + sum(w[l] * z[t - l] for l in range(3, t + 1))
    a = [1.0] + [0.0] * total
    for k in range(max(ks) + 1):
        if k in ks:
            p = [a[t] * z[total - t] for t in range(total + 1)]
            mass = sum(p)
            mean = sum(t * p[t] for t in range(total + 1)) / mass
            rms = sqrt(sum((t - mean) ** 2 * p[t] for t in range(total + 1)) / mass)
            yield k, mass / z[total], mean, rms
        a = [sum(w[l] * a[t - l] for l in range(3, t + 1)) for t in range(total + 1)]


if __name__ == "__main__":
    for n in range(1, 17):
        formula = sorted(d for d, m in fragments(n) for _ in range(m))
        assert sorted(components(n)) == formula
    print("components agree with the formula for 1..16 atoms")
    print("limits:", 1 - ETA**-2, log(ETA), 2 * log(ETA), log(PHI))
    for n in (50, 100, 400, 1000):
        data = list(fragments(n))
        number = sum(m for _, m in data)
        frozen = sum(m for d, m in data if d == 1)
        largest = max(d for d, _ in data)
        print(n, frozen / number, log(number) / n, log(largest) / n)
    mu, var = sqrt(5) * PHI**2, 6 + sqrt(5)
    print("mean and variance of a block:", mu, var)
    for n in (100, 200, 400):
        for k, mass, mean, rms in positions(n, (1, 2, 3, int((n + 5) / mu / 2), int((n + 5) / mu))):
            print(n, k, round(mass, 4), round(mean - k * mu, 4), round(rms**2 / k, 4))
