"""Checks of the saddle point of the SU(N) Polyakov-loop model with S_g = b rho^2 (arXiv:2111.00474):
start of the density at the critical surface, monotonicity of mu(u), dF/dmu = u and the closed form
of dmu/du, on a grid of couplings."""
from math import acosh, asinh, exp, log, sqrt


def R(K, u): return (1 - K) + u * (1 + K)
def T(K, u): return K * R(K, u) ** 2 / (1 - K * K) ** 2
def X(K, u, b): return 1 - b * (1 - K) * ((1 - K) + u * (1 + K) ** 2) / R(K, u) ** 2
def Y(K, u, b): return X(K, u, b) - b * u / T(K, u)
def ell(K, u): return log(R(K, u) / (u * (1 + K)))
def tau(K, u): return K / (1 + K) ** 2 + u * K / (1 - K)


def solve(u, b, al):
    """K with T X Y = al^2/4; the left side is increasing in K."""
    lo, hi = 0.0, 1.0
    for _ in range(200):
        K = (lo + hi) / 2
        if K in (lo, hi):
            break
        if T(K, u) * X(K, u, b) * Y(K, u, b) > al * al / 4:
            hi = K
        else:
            lo = K
    return (lo + hi) / 2


def mu(u, b, al):
    K = solve(u, b, al)
    return u * ell(K, u) - log(K) / 2 - 1 + 2 * K / (1 + K) + log(X(K, u, b) / Y(K, u, b)) / 2


def slope(u, b, al):
    K = solve(u, b, al)
    y, r = (1 - K) / R(K, u), R(K, u) ** 2
    return ell(K, u) - y + y * (r + b * (1 - K) ** 2) / (
        r - b * ((1 - K) ** 2 + 2 * u * (1 - K * K)))


def energy(u, b, al):
    """The effective action at the saddle point."""
    K, m = solve(u, b, al), mu(u, b, al)
    t = tau(K, u)
    rho = sqrt(t * (t + u) / T(K, u))
    A, B, eta = (t + u) / rho, t / rho, asinh(u / al / rho)
    f = 1.5 * u - (1 + u) ** 2 * log(1 + u) / 2 + u * u * log(u) / 2
    phi = ((1 + 2 * u) * log(1 - K) + (u * u + 2 * u) * log(1 + K)
           - (1 + u) ** 2 * log(R(K, u) / (1 + u))) / 2 + K / (1 + K) ** 2 \
        + 2 * u * K / (1 - K) - u * K / (1 + K)
    ch = (exp(eta) + exp(-eta)) / 2
    return b * rho ** 2 + al * rho * ch + (m - eta) * u - rho * (A + B) + u * log(A) + f + phi


def mu_c(h): return acosh(1 / h) - sqrt(1 - h * h) if h < 1 else 0.0


for b in (0, 0.3, 0.6, 0.9, 0.99):
    for al in (0.01, 0.05, 0.2, 0.5, 1.0, 2.0):
        us = [10 ** (-5 + 0.1 * i) for i in range(66)]
        ms = [mu(u, b, al) for u in us]
        assert all(x < y for x, y in zip(ms, ms[1:])), (b, al)
        # the limit u -> 0 is slow at alpha = 1 - b, hence the small u
        start = mu(1e-10, b, al)
        assert abs(start - mu_c(al / (1 - b))) < 1e-4, (b, al, start, mu_c(al / (1 - b)))
        for u in (0.02, 0.3, 2.0):
            d = 1e-4 * u
            dm = mu(u + d, b, al) - mu(u - d, b, al)
            assert abs(dm / (2 * d) / slope(u, b, al) - 1) < 1e-4, (b, al, u)
            assert abs((energy(u + d, b, al) - energy(u - d, b, al)) / dm - u) < 1e-4 * (1 + u)
print("saddle point: critical surface, monotonicity, dmu/du and dF/dmu = u agree on the grid")
