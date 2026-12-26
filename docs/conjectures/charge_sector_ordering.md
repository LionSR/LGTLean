# The ordering of the charge sectors for `m ≥ 0`: a self-contained note

Status: Theorems 1 and 2, and Theorem 3 for `m > 0`, are proved in Lean. The case `m = 0` of Theorem 3 is a paper proof,
not formalized; it was checked by a second reader, as was section 5. Every inequality marked (N) below was compared with exact diagonalization for `N ≤ 8` and random `J`, `m`,
without a violation. The conjecture is that of arXiv:2409.13510, `main.tex`, lines 375–379; for `m < 0` it is false
(`one_dimensional_hamiltonian.md`).

| Statement | Declaration (`LGTLean/Models/Schwinger/`) |
|---|---|
| `E(q) + J/2 ≤ E(q+1)` for `0 ≤ q < N/2` | `chargeEnergy_add_half_le` (`ChargeSectorOrdering.lean`) |
| convexity of `E` | `two_mul_chargeEnergy_le` |
| Theorem 2 | `chargeEnergy_neg_ordering_iff` |
| Theorem 3, `m > 0` | `chargeEnergy_zero_lt_neg_one` (`ChargeSectorsPositiveMass.lean`) |
| both halves if `3 m g² a³ > 1` | `chargeEnergy_ordering` |
| both halves for `m = g`, `a = 1/g` | `chargeEnergy_ordering_source` |
| (e), (f) | `windowEnergy_add_le`, `windowEnergy_add_add_le` (`HeightWindows.lean`) |
| (d), the block bound | `windowEnergy_add_pairGain_le`, `windowEnergy_lt` (`HeightGap.lean`) |

The Lean proof replaces the path integral by finite sums over walks of pairs of configurations, in which one of the two
hops or both stay in every step (`HeightExchange.lean`, `WalkEnergy.lean`, `HeightSystem.lean`, `HeightOrdering.lean`).

## Result

`N` is even, `J, w > 0`. `E(q)` is the lowest energy of the sector of charge `q`.

* **Theorem 1.** For every `N` and every real `m`: `E(0) < E(1) < E(2) < …`. The half `q ≥ 0` of the conjecture holds.
* **Theorem 2.** For every `N`, the half `q ≤ 0` is equivalent to `E(-1) > E(0)`.
* **Theorem 3.** `E(-1) > E(0)` holds for every `N` if `m = 0`, and for every `N` if `m > 0` and `(m + ε/2)(3J/2 +
  ε/2) > w²`, where `ε = √((J/2+m)² + w²) - (J/2+m) > 0`. In particular `3 m J > 2 w²` suffices.

At `a = 1/g`, that is `J = w = g/2`, the condition of Theorem 3 is satisfied for `m ≥ 0.18 g`. So the conjecture holds
at the parameters `m = g`, `a = 1/g` of the source for every even `N`.

**Open:** `E(-1) > E(0)` for `m > 0` below the bound of Theorem 3.

## 1. Paths

A configuration on sites `0, …, n-1` is a sequence `L_{-1}, L_0, …, L_{n-1}` of integers. On a chain of *type A* the
step `L_v - L_{v-1}` is `0` or `+1` at even `v` and `0` or `-1` at odd `v`. A nonzero step is a particle and costs
`m`; the links `0, …, n-2` cost `J L²`; a hop changes one of `L_0, …, L_{n-2}` by one, with amplitude `-w`. This is
the Hamiltonian of the source plus the constant `mN/2`, after a change of signs of the basis that makes every hopping
amplitude negative.

`A_n(x→y)` is the lowest energy with `L_{-1} = x`, `L_{n-1} = y`. So `E(q) = A_N(0→q)`. Put `F_N(k) = A_N(k→k)` and
`F_N = F_N(0) = E(0)`, `F_0 = 0`. *Type B* has the two parities interchanged.

* **Glide.** `L_j ↦ -L_{j-1}` maps chains of type A on `[0, n-1]` to chains with the same rule for even and odd sites
  on `[1, n]`, with ends `-x, -y`. Energies are unchanged.
* **Reversal.** For even `n`, `A_n(x→y) = A_n(y→x)`.

**Path integral.** Since every off-diagonal element of `-H` is `w` or `0`, `Tr e^{-TH}` is an integral with positive
weights over functions `L_j(τ)`, periodic in `τ ∈ [0, T]`: a factor `w dτ` for each jump of one `L_j` by `±1`, and
`exp(-∫ (J Σ L_j² + m · number of particles) dτ)`. Almost surely no two jumps happen at the same time. An inequality
`Tr Tr ≤ C Tr Tr` between products of two traces for all `T`, with `C` replaced by `e^{-cT}` where a cost decreases,
gives an inequality between sums of two lowest energies as `T → ∞`.

## 2. The exchange

Let `P`, `Q` be two paths with the same step rule on a common interval of links, and let `C` be the union of the
components of `{(j,τ) : P > Q}` that meet one end of the interval (or the same for `P < Q`). Suppose that `P - Q ≥ 0`
at all times on each end column that is used. For the shifted version below this is required of `Q - 1 - P`. (An earlier
version asked for a strict sign, which fails in (e): there the two paths can be equal at the ends. Then the exchange is
still reversible, and does nothing where they are equal.)

**Lemma (exchange).** Exchanging `P` and `Q` on `C` gives two allowed paths. The map is injective, and it preserves
the number of jumps and of particles. *Proof.* At neighbouring links the difference `P - Q` changes by at most one,
because both steps are taken from the same two values. In time it changes by one at a jump. So at the boundary of `C`,
just outside, `P = Q`, and the exchange is allowed there: a step from a point of `C` with `P = Q + 1` to a point with
`P = Q` outside is a pair of different steps, which is interchanged. For the new pair, `C` is a union of components of
`{P < Q}` that meet the same end, again with equality just outside. So `C` is recovered
from the result. Here the sign on the end column is needed: a component of `{P < Q}` of the original pair that met the
same end would remain, and could not be told from `C`. ∎

The energies of single links are only permuted, on links where both paths have the cost `J L²`.

**Lemma (exchange with shift).** Let `C` be the union of components of `{Q - 1 > P}` that meet given ends. Put `(P',
Q') = (P+1, Q-1)` on `C` and `(P', Q') = (Q, P)` outside. This gives two allowed paths, the map is injective, and the
electric energy does not increase. *Proof.* With `Q̃ = Q - 1` it is `P' = P + 1`, `Q' = Q̃` on `C` and `P' = Q̃ + 1`,
`Q' = P` outside: the exchange of `P` and `Q̃` outside `C`, followed by a shift of the first path. On `C`, `Q ≥ P +
2`, so `(P+1)² + (Q-1)² < P² + Q²`. Outside, the squares are permuted. ∎

On a link where only one path has the cost `J L²`, the change of the cost has to be computed. This is done in each
case below.

## 3. Consequences for every `N` and `m`

**(a) Convexity (N).** `2 E(q) ≤ E(q-1) + E(q+1)`. Use the exchange with shift for `P: 0→q-1` and `Q: 0→q+1`, with the
right end in `C`. At the left end `Q - 1 < P`. The results are both `0→q`.

**(b) (N)** `2 E(1) ≥ F_N(0) + F_N(1)`: exchange `P: 0→1` with its reversal `1→0`.

**(c) (N)** `F_N(1) ≥ F_N(0) + J`. Take `P: 1→1` on `[0, N-1]` and let `Q: -1→-1` on `[1, N]` be of the ensemble of
its glide. Use the exchange with shift with the roles of `P` and `Q` interchanged. On the common links `0, …, N-1` the
two ends are always in `C`: at the link `0`, `Q = -1` and `P ∈ {1, 2}`; at the link `N-1`, `P = 1` and `Q ∈ {-1, -2}`.
So `P' = P - 1` and `Q' = Q + 1`
there. The shift also acts on the links outside the common interval: on the link `-1` of `P`, from `1` to `0`, and on
the link `N` of `Q`, from `-1` to `0`. These links have no cost. Both results are `0→0`. At the link `0` only `P` has a cost, and it
decreases by `J (2P - 1) ≥ J`. At the link `N-1` only `Q` has a cost, and it decreases by `-J (2Q + 1) ≥ J`. Hence `2
F_N(1) ≥ 2 F_N(0) + 2J`.

*Proof of Theorem 1.* By (b) and (c), `E(1) ≥ E(0) + J/2`. By (a) the increments of `E` do not decrease. *Theorem 2*
is (a) as well.

## 4. `m = 0`

As in (b), `2 E(-1) ≥ F_N(0) + F_N(-1)`. For `N ≥ 4` it remains to show `F_N(-1) > F_N(0)`. (For `N = 2`, `E(-1) = m`
and `E(0) = J/2 + m - √((J/2+m)² + w²) < m` for `m ≥ 0`.)

Put `h_j = L_j - k - 1/2` for even `j` and `h_j = L_j - k` for odd `j`. Then `h` has steps `±1/2` and vanishes at both
ends, for every `k`. For `m = 0` the potential is `J (h + k + 1/2)²` on even links and `J (h + k)²` on odd links. For
`k = -1`, reflect `h ↦ -h`: the potentials become `J (h + 1/2)²` and `J (h + 1)²`. So `F_N(-1) - F_N(0) = G(1) -
G(0)`, where `G(t)` has the potentials `J (h + 1/2)²` on even and `J (h + t)²` on odd links, and `G'(t) = 2J Σ_{j odd}
⟨h_j + t⟩_t`.

The substitution `h = -g - 1` maps the system at `1 - t` to the system at `t` with ends `-1` in place of `0`. Hence

    G'(t) + G'(1-t) = 2J Σ_{j odd} (⟨h_j⟩_t^{ends 0} - ⟨h_j⟩_t^{ends -1}).

The interactions in space and in time are log-concave functions of differences of heights (in discrete time, the
weights `1, wδ, 0` of a change by `0, ±1, ±2`), so the FKG inequality holds and the means are nondecreasing in the
boundary values. Each term is nonnegative. It is positive: with stochastic domination, equal means would give equal
distributions of `h_j`, but the ground state is positive on every configuration of the sector, and the largest
possible value of `h_j` is larger by one for the ends `0`. ∎

The argument does not extend to `m > 0` as it stands. The mass adds `2 m_j h_j` on even and `-2 m_j h_j` on odd links,
and one obtains

    F_N(-1) - F_N(0) = 2m + ∫ (Σ_{j even} d_j dx + Σ_{j odd} d_j dy),

with `d_j ≥ 0` the difference of the means for the ends `0` and `-1` in the potentials `J h² + x h`, `J h² + y h`,
along any path from `(x, y) = (J + 2m, -2m)` to `(J, J)`. Since `x` decreases, the first integral is negative.

## 5. `m > 0`

Let `n = N - 1`, `N ≥ 4`.

**(d) (N)** `F_N ≤ F_{N-2} - ε`. Trial state: the ground state on the first `N - 2` sites times that on the last two,
with the link between them at `L = 0`.

**(e) (N)** `2 A_n(0→0) ≥ F_N + F_{N-2}`. Exchange `P: 0→0` on `[0, n-1]` with `Q: 0→0` on `[1, n]`, of the ensemble
of its glide. At the link `0`, `P ≥ 0 = Q`; at the link `n - 1`, `P = 0 ≤ Q`. The results live on `[0, n]` and `[1,
n-1]`.

**(f) (N)** `2 A_n(0→-1) ≥ F_N + F_{N-2} + J`. Exchange with shift for `P: 0→-1` on `[0, n-1]` and `Q: 0→1` on `[1,
n]`, with the right end in `C`. At the link `n-1`, `P = -1` and `Q ∈ {1, 2}`, so this end is always in `C`; at the
link `0`, `Q - 1 = -1 < P`. The results are `0→0` on `[1, n-1]` and on `[0, n]`. At the link `n-1` only `Q` has a
cost, and it decreases by `J (2Q - 1) ≥ J`.

*Proof of Theorem 3.* By (d), (e), (f), `A_n(0→0) ≥ F_N + ε/2` and `A_n(0→-1) ≥ F_N + ε/2 + J/2`. In the sector of
charge `-1` the last step goes to `-1`. Either `L_{N-2} = 0` and the last site carries a particle, or `L_{N-2} = -1`.
The Hamiltonian is a block matrix for these two cases. The diagonal blocks are at least `F_N + ε/2 + m` and `F_N + ε/2
+ J/2 + J`. The other block is the hop on the last link, of norm at most `w`. So

    E(-1) - E(0) ≥ lowest eigenvalue of [[m + ε/2, -w], [-w, 3J/2 + ε/2]],

which is positive under the stated condition. ∎

**Larger blocks, floating point only.** Treating the last three sites exactly in the same way gives at `a = 1/g` a
positive bound on the grid `m/g = 0.1, 0.105, …, 0.2`, for every `N`. It uses the bounds (e), (f) for other end values
and induction in `N`. For `m/g ≤ 0.09`, and for blocks of up to nine sites at `m/g ≤ 0.05`, the bound is negative. So
this method alone does not reach `m = 0`.

## 6. What is missing

`E(-1) > E(0)` for small `m > 0`. Each of the following would suffice, and holds in all numerical tests (`N ≤ 8`):

* the number of particles in the ground state of `F_N(-1)` is at least that of `F_N(0)`, for `m ≥ 0`. Then `F_N(-1) -
  F_N(0)` is nondecreasing in `m`;
* moving the centre of the potential of the first link alone from `0` to `1` does not lower `F_N`. This is enough
  because the exchange with shift gives `F_N(-1) ≥ F_N[c = (1, 0, …, 0)]`, with `J (L_0 - 1)²` in place of `J L_0²`.

A pointwise comparison of the mean heights for `k` and `-1-k` is false: for `m ≥ 0` it is violated numerically.
