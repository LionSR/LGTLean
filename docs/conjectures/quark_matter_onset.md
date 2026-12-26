# Quark matter in `SU(N)` at strong coupling: the onset and the first densities

Status: section 1 is proved in Lean (`LGTLean/Examples/BaryonOnset.lean`). Sections 2–4 are perturbation theory on paper, with a numerical check
of the one coefficient that matters; nothing in them is a theorem.

Setting: `SU(N)`, one colour multiplet of quarks per vertex, `H = a Σ E² + Σ m_x ψ†ψ +` plaquettes `+` hopping, `m_x = ± M` staggered, all couplings at
most `θ`, `σ = a C_F`, `D = 2M + σ`, chemical potential `μ`, torus of side `L`, dimension `d`. `A` is the sublattice with `m = +M` (empty at `μ = 0`), `B`
that with `m = -M` (filled). `n₀ = N |V|/2`.

## 1. In Lean: the onset is within `O(θ)` of `M`

With `δ = 160 e N d θ < M`, `δ ≤ σ`: `E(N₀) ≥ E₀ + (M - δ)|N₀ - n₀|` for every quark number, `E(N|V|) ≤ E₀ + (M + δ) n₀`, a unique gapped ground state for
`|μ| ≤ M - δ` and for `μ ≥ M + δ`. A chemical potential is a shift of the masses, `H(m) - μ𝒩 = H(m - μ)`. The interval `|μ - M| < δ` is not covered.

## 2. Second order: no interaction

For `|μ - M| ≪ M, σ` the states of low energy have no flux, `B` filled, and every vertex of `A` empty or filled (`b_x = 0, 1`). On a link from an empty vertex to
a filled one a quark can hop and return: energy `-e₂`, `e₂ = N t²/D`. Next to a filled vertex of `A` it cannot. So a baryon costs `N(M - μ) + 2 d e₂`, the same for all
arrangements: `μ_c = M + 2 d t²/D + O(θ³)`, in the interval of section 1.

## 3. Fourth order: repulsion

Terms on one link, or on links that meet in a vertex of `A`, change only `μ_c`. Two links from one vertex of `B` to two vertices `x, y` of `A` give an energy when both `x` and `y` are
empty, `W (1 - b_x)(1 - b_y)`, which is `W b_x b_y` up to terms in `b_x + b_y`:

- the connected part of the second order squared is `+2 (N t²)²/D³`;
- the two hops can be done in two orders and undone in two orders, with the energy `2D` in between: `-4 ‖T_x T_y Ψ‖²/(D · 2D · D)`. The two quarks leave the same vertex, so their colours there
  are different: `‖T_x T_y Ψ‖² = N(N - 1) t⁴`, not `N²t⁴`.

`W = (2 t⁴/D³) (N² - N(N - 1)) = 2 N t⁴/D³ > 0`.

The exclusion principle at the vertex between them makes two empty vertices, and so two baryons, **repel**. Exact diagonalisation of the cluster of one filled and two empty vertices for `N = 2, 3`
(`numerics/quark_matter_repulsion.py`) gives the ratios 0.996 and 0.995 to this formula at `t = 0.05`, `M = 1`, `σ = 0.7`, and tends to one like `t²`.

Other terms. A closed loop of hops around a plaquette leaves flux and has to be closed by the plaquette term, order `t⁴β`. A baryon moves from one vertex of `A` to another through the filled vertex
between them: its `N` quarks go to the empty vertex and are replaced, `2N` hops, order `t^{2N}`. For `N ≥ 3` both are smaller than `W` if all couplings are of one order. **For `N = 2` the motion is of the order
`t⁴` of `W`**, and what follows does not apply.

## 4. The densities for `N ≥ 3`: a staircase, not one jump

To fourth order the energy is a sum over the vertices `z` of `B`, with `n_z` the number of filled neighbours of `z`, `h = N(μ - μ_c)`:

`Σ_{z ∈ B} [ W n_z(n_z - 1)/2 - h n_z/(2d) ]`.

Each term is least for `n_z = k` if `2dW(k - 1) < h < 2dWk`, `k = 0, …, 2d`. All terms can be least at once: label `x ∈ A` by `Σ_i (2i - 1) x_i mod 4d`; the `2d` neighbours of a vertex of `B` have the
`2d` different labels of one parity, so filling `k` of these labels gives `n_z = k` for all `z` (for `4d | L`). So the expected ground states have

`k/(2d)` of the vertices of `A` filled, `k = 0, 1, …, 2d`, with the steps at `μ = μ_c + (2dW/N) k`, `k = 0, …, 2d - 1`.

There are `2d` jumps instead of one, each of `1/(2d)` of the full jump, in a window of width `(2d - 1) 4 d t⁴/D³`. Between the jumps the density does not change.

- `d = 1`: one intermediate density, every second vertex of `A` filled, a crystal with two ground states.
- `d ≥ 2`: many arrangements have the same `n_z = k`. For `d = 2`, `k = 1` they are the packings in which every 2 × 2 block of `A` has one baryon; rows can slide. Whether higher orders select a crystal is open, and
  a gap is not expected from this order alone.

## 5. What could be proved

The method for first-order transitions with finitely many patterns (Pirogov–Sinai theory) applies to `d = 1`, where all ground states of the fourth-order energy are periodic and finitely many. For `d ≥ 2` it does not, because of the
degeneracy. The densities alone need less: an energy bound `E(N₀) - μN₀ =` (fourth-order minimum) `+ O(θ⁵)|V|` from above and below would give the density up to `O(θ)` away from the steps, by convexity in `μ`. It needs the
effective Hamiltonian to fourth order with an error that is extensive and uniform in `L`.

## 6. Literature

- de Forcrand and Fromm, arXiv:0907.1915v2: one flavour of massless staggered quarks on a Euclidean lattice at infinite coupling, by Monte Carlo. At `T = 0` the transition to the dense phase is strongly first order. The
  measured potential of two baryons has a strong attraction for nearest neighbours, explained by an excluded volume for the mesons, and a slight repulsion at distance `a√2`. Near `μ_c` with a large staggered mass the
  added baryons all sit on `A`, so the attractive distance does not occur, and `a√2` is one of the two distances (with `2a`) at which the repulsion of section 3 acts. The two models differ in mass and in the treatment of time.
- Bringoltz and Svetitsky, arXiv:hep-lat/0211018v2: the effective Hamiltonian at strong coupling and nonzero baryon density, a generalized antiferromagnet, in a `1/N_c` expansion.
- Bringoltz, arXiv:hep-lat/0612010v1: the effective action at nonzero chemical potential suggests a crystal, a chiral density wave, which mean-field theory finds unstable.

In web searches (2026-12-26) and in these sources, of which only the passages named were read, no statement of the staircase above was found; that is no claim that it is new. The literature on quantum Pirogov–Sinai theory was not searched.
