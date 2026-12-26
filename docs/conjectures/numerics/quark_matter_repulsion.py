"""Fourth-order pair energy of two vertices x, x' of A with a common neighbour z in B, by exact diagonalisation.

Prints W = E(0,0) + E(1,1) - E(1,0) - E(0,1), E(b, b') the energy with x, x' empty (0) or filled (1),
divided by the formula 2 N t^4 (1/D^3 + 1/(2 s D^2)), D = 2M + s; and the part E(0,0) - 2 E(one link)
divided by 2 N t^4/D^3, which leaves out the hops from a filled neighbour into the hole at z.
See docs/conjectures/quark_matter_onset.md. All ratios tend to one for t -> 0."""
# link states: no flux, U_ab|0> = |ab>/sqrt N, (U_ab)^dagger|0> = |ab~>/sqrt N. More flux on one link is left
# out: at order t^4 it gives terms for one vertex of A, which cancel in W, and the motion of a baryon from x
# to x' (order t^{2N}), which is therefore absent here.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl


def jw(n, i):
    Z = sp.diags([1., -1.]); c = sp.csr_matrix([[0, 1.], [0, 0]]); I = sp.identity(2)
    r = sp.identity(1)
    for k in range(n):
        r = sp.kron(r, Z if k < i else (c if k == i else I), format='csr')
    return r


def energies(N, fill, t, M, s, k=1):
    """The k lowest energies above that of the product state; fill: occupations (0/1) of the vertices of A."""
    nA = len(fill); nf = N * (1 + nA); F = [jw(nf, i) for i in range(nf)]; dl = 1 + 2 * N * N
    If = sp.identity(2 ** nf, format='csr')

    def link(op, l):
        r = sp.identity(1)
        for j in range(nA):
            r = sp.kron(r, op if j == l else sp.identity(dl), format='csr')
        return r
    El = sp.diags([0.] + [s] * (2 * N * N))
    num = [f.T @ f for f in F]
    mass = -M * sum(num[:N]) + M * sum(num[N:])
    H = sp.kron(mass, sp.identity(dl ** nA), format='csr')
    for l in range(nA):
        H = H + sp.kron(If, link(El, l), format='csr')
        for a in range(N):
            for b in range(N):
                U = sp.lil_matrix((dl, dl)); r = 1 / np.sqrt(N)
                U[1 + a * N + b, 0] = r; U[0, 1 + N * N + a * N + b] = r
                X = t * sp.kron(F[N + l * N + a].T @ F[b], link(U.tocsr(), l), format='csr')
                H = H + X + X.T
    H = H.tocsr()
    idx = int('1' * N + ''.join(str(f) * N for f in fill), 2) * dl ** nA
    seen = {idx}; fr = [idx]
    while fr:  # connected component of the product state
        nx = []
        for i in fr:
            for j in H.indices[H.indptr[i]:H.indptr[i + 1]]:
                if j not in seen:
                    seen.add(j); nx.append(j)
        fr = nx
    ii = np.array(sorted(seen)); h = H[ii][:, ii]
    base = -M * N + M * N * sum(fill)
    if len(ii) < 2500:
        e = np.linalg.eigvalsh(h.toarray())[:k]
    else:
        e = np.sort(sl.eigsh(h, k=k, which='SA', tol=1e-14, ncv=60)[0])
    return e - base


if __name__ == '__main__':
    for M, s in ((1., .7), (1., 2.)):
        D = 2 * M + s
        for N in (2, 3):
            for t in (.05, .1):
                one = energies(N, (0,), t, M, s)[0]
                e00 = energies(N, (0, 0), t, M, s)[0]
                e11 = energies(N, (1, 1), t, M, s)[0]
                e10 = energies(N, (1, 0), t, M, s)[0]
                W = e00 + e11 - 2 * e10
                print(f'M={M} s={s} N={N} t={t}  W/formula {W / (2 * N * t**4 * (1 / D**3 + 1 / (2 * s * D**2))):.4f}'
                      f'  part/formula {(e00 - 2 * one) / (2 * N * t**4 / D**3):.4f}  E(1,1) {e11:.1e}')
