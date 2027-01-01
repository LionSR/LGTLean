# The number of physical states of ℤ_N gauge theory is not a power of two

Source: Turco, Spagnoli, Roggero, *Binary Gauss Stabilizers for Abelian Lattice Gauge Theories*,
arXiv:2607.14861, file `Error-correction-Gauss-law.tex`.

**Already settled.** Both conjectures of this source were proved in Lean before this note was written,
on the branch `claude/eloquent-newton-i1a11c`: the power of two in
`LGT.finrank_staggeredPhysical_ne_two_pow` (every connected lattice with half of the sites odd) and
`LGT.finrank_staggeredPhysical_hypercubicTorus_ne_two_pow`; the need for non-Clifford stabilizers
(line 1189) in `LGT.binaryPhysical_ne_clifford_fixed` (d ≥ 2, η ≥ 3, hypercubic torus of even size).
The valuation below agrees with the one there, given by the recursion v_{η+1}(m) = v_η(⌊m/2⌋) + (m mod 2),
v_0(m) = m − 1 for m ≥ 2; this note only solves the recursion in closed form. It is not stronger and covers no
further lattice. What follows is a second proof, kept on paper.

## The conjecture

- Lines 235–240, `number-of-physical-states`: a lattice with V sites, E links, staggered fermions and
  gauge group ℤ_N has D = N^{E−V} ∑_{c=0}^{N−1} (2 + 2cos(2πc/N))^{V/2} physical states.
- Line 347: "D is a power of 2 for N=2, while for N>2, we conjecture that D is not a power of 2."
- Lines 1232–1256 (appendix): V is even, N = 2^η, and D = N^{E−V+1} ∑_r C(V, V/2 + rN). The case
  N > V/2 is settled there. Then: "we run a numerical check, up to V=600, for every N ≤ V/2 […]. Thus,
  we conjecture that V=2 is the only case where D is a power of 2 with N>2."

It is used at lines 344–352: a space fixed by a group of Pauli stabilizers has dimension a power of 2, so
the physical space of a ℤ_{2^η} theory, η > 1, is not such a space. At V = 2 the dimension does not exclude it.

## Proof (on paper)

Put V = 2n, N = 4M with M = 2^k, n = qM + r with 0 ≤ r < M, and let s(r) be the number of binary
digits 1 of r. Let S_N(n) = ∑_j C(2n, n + jN), and v the 2-adic valuation.

**Claim.** v(S_N(n)) = q − 1 + s(r) if 2n ≥ N, and v(S_N(n)) = s(n) if 2n < N.

The conjecture follows: v(S_N(n)) ≤ n, while S_N(n) ≥ C(2n, n) > 2ⁿ for n ≥ 2.

1. For 2n < N only j = 0 contributes, and v(C(2n, n)) = s(n).
2. Let A(n) = ∑_j (−1)^j C(2n, n + 2jM). Then 2 S_N(n) = S_{N/2}(n) + A(n).
3. v(A(n)) = q + s(r). Let U g(j) = g(j+1) + 2g(j) + g(j−1) on even functions with g(j + 2M) = −g(j);
   then A(n) = (Uⁿδ)(0). On these functions the outer terms of U^M cancel, so
   U^M = 2T with T g(j) = ∑_{|l|<M} c_l g(j − l), c_l = C(2M, M+l)/2, c_0 odd, v(c_l) = k − v(l).
   Let W(j) = k − min(v(j), k). The conditions v(g(j)) ≥ ρ − W(j) for all j and v(g(0)) = ρ are preserved
   by T: W is ultrametric, and at j = 0 the terms l and −l are equal. They hold for U^r δ with
   ρ = s(r), because C(2r, r)/C(2r, r+j) = C(r+j, j)/C(r, j) and v(C(r+j, j)) ≤ k − v(j).
4. Induction on N, from S_2(n) = 2^{2n−1}. For 2n ≥ N, q ≥ 2, and by induction
   v(S_{N/2}(n)) = 2q − 1 + s(r) > q + s(r). So v(S_N(n)) = q + s(r) − 1.

## Status

Paper proof above; the valuations are confirmed by `scripts/numerics/check_physical_states_power_of_two.py` for
N ≤ 256 and V ≤ 838. For the Lean proof see the top of this note.

Scope: N = 2^η, as in the source's appendix; other N are not considered there. The second conjecture is not addressed here.
