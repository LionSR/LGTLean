# The gap of compact QED in 2+1 dimensions at intermediate coupling

**Status, 2027-01-01.** The version of Theorem 1 for `g⁴ ≥ 21` (section 5) is proved in Lean, `LGTLean/Examples/CompactQEDClosedFluxGap.lean`.
Theorem 2 is proved in Lean for every nonempty open rectangle. The other arguments without a named declaration are unrefereed paper arguments.
The proof of Theorem 1 was read a second time, independently and step by step, in both versions (`g⁴ ≥ 19`, and `g⁴ ≥ 21` in section 5),
and the constants were recomputed in rational arithmetic; no error was found. (A) and (B) were also tested by enumeration for random `T` on
2 to 4 plaquettes. The Lean proof of Theorem 2 works directly with the continuous-time semigroup.

| | Statement |
|---|---|
| **Proved on paper** | A gap uniform in `L` for `g⁴ ≥ 19` (`g ≥ 2.09`), without static charges, at least `1.5 g²` (Theorem 1). **In Lean: `g⁴ ≥ 21`, at least `(5/4) g²`**, `LGT.CompactQED.exists_isGappedGroundStateOn_square_of_le` |
| **Proved in Lean** | At every `g ≠ 0` and `L ≥ 2`, the gap is the decay rate of the sum of the two-time height correlations (Theorem 2), `LGT.CompactQED.exists_height_gap` |
| **Proved on paper** | `H` is a limit of anisotropic Villain models, but the bare fugacity of the Göpfert–Mack expansion vanishes in this limit (section 3) |
| **Known** | Euclidean isotropic Villain model at weak coupling: a lower bound of the mass is asserted by Göpfert and Mack, with the details left to the reader. Not at intermediate couplings, by their own words |
| **Open** | A gap uniform in `L` for `g⁴ < 19`; so the area law has a hypothesis there |

## 0. The model and its dual

Notation of `area_law_result.md`. In units of `g²/2`, with `κ = 1/g⁴`,

`H = D - κ ∑_p (U_p + U_p†)`, `D = ∑_e l_e²`.

Without static charges the flux is closed, and `l_e = h_p - h_q` for integer heights `h` on the `(L-1)²` plaquettes, `h = 0` outside, with
`p`, `q` the plaquettes at `e`. This is a bijection, and `U_p` raises `h_p` by one. So `H` is a model of integer heights in two dimensions with
a quantum kinetic term, and its path measure is a model of heights in **three** dimensions, one of them continuous time.

## 1. Theorem 1: a gap for `g⁴ ≥ 19`

**Theorem 1.** Let `g⁴ ≥ 19`. For every `L ≥ 2`, `H` has among the states without static charges a unique ground state, and the gap
above it, in the original units, is at least `(g²/2)(4 - 10 κ M) ≥ 1.5 g²`, with `M < 1.88` defined in (1).

The method is that of the library, `Ω = e^S |0>` with `S` a sum of creation operators. Three facts about closed fluxes improve the constant:
a closed flux has at least four links; it touches few plaquettes; and a factor of `e^(-S)` acts only on links that a factor of `e^S` has
filled before.

### Lemma (counting)

*Let `y` be a nonzero closed flux with `n` nonzero links. At most `2n - 3` plaquettes contain a link of `y`. If `e` is a link of `y`, at most
`2n - 5` of the plaquettes that do not contain `e` contain a link of `y`.*

*Proof.* A closed flux has no vertex with exactly one nonzero link. In the top row of vertices of `y`, the leftmost vertex has no link upwards
or to the left, so it has the links to the right and downwards, and one plaquette contains both. The same holds for the rightmost vertex of
this row and for the two extreme vertices of the bottom row. These four corners are different. A plaquette that contains `r` of the corners
contains at least `2, 3, 4, 4` links of `y` for `r = 1, 2, 3, 4`, so counting it once instead of once for each link saves at least
`1, 2, 3, 3`. In total at least 3 are saved, from at most `2n` incidences. For the second claim remove the plaquettes at `e`: two, or
one if `e` is on the boundary, and then there are at most `2n - 1` incidences. ∎

Equality holds for a single plaquette, `n = 4`.

### The equation for `S`

For a nonzero closed flux `y` let `a†_y` map a configuration that vanishes on the links of `y` to the one with `y` added, and all others to zero.
These operators commute, and `a†_y a†_z = 0` if `y` and `z` share a link. Let `S = ∑_y T(y) a†_y`. Then `[D, a†_y] = D(y) a†_y`, with
`D(y) = ∑ y_e²`, and `(H - E) e^S |0> = 0` is, for all `x ≠ 0`,

`D(x) T(x) = κ ∑_p ∑_± <x| e^(-S_p) U_p^± e^(S_p) |0>`,

with `S_p` the part of `S` with the `y` that meet `p`; the others commute with `U_p`.

### Bounds for one plaquette

Let `σ` bound `∑_{y ∋ e} |T(y)|` for all links `e`, and

`q = 1 + σ + σ²`, `M = (1 + 2σ) q³`.                                                                (1)

**(A)** *The sum over `x` of the absolute values of all terms of `<x| e^(-S_p) U_p e^(S_p) |0>` is at most `q⁴`.* A term is a set of creators
from `e^(S_p)`, disjoint, that meet `p` (*right*), and a set of creators from `e^(-S_p)`, disjoint, that meet `p` (*left*). `U_p` changes all four
links of `p`. A left creator needs that all its links on `p` are zero after `U_p`; such a link was `∓1` before, so a right
creator covers it. If the right creators cover given links, the left ones give at most a factor `1 + σ` for each of these links. A right creator that covers `j`
links of `p` is counted with weight `|T|(1 + σ)^j / j` at each of them. As `(1 + σ)^(j-1) ≤ j` for `j ≤ 4`, the sum is at most
`(1 + σ(1 + σ))⁴`.

**(B)** *The same sum over the terms that contain a given creator `y`, with `y` meeting `p`, is at most `|T(y)| M`.* If `y` is on the right and
covers `j ≥ 1` links, it is at most `|T(y)| (1 + σ)^j q^(4-j) ≤ |T(y)| (1 + σ) q³`. If `y` is on the left, choose one of its links on `p`; a right creator `z` covers it,
and the sum is at most `|T(y)| ∑_z |T(z)| (1 + σ)^(j(z)-1) q^(4-j(z)) ≤ |T(y)| σ q³`.

### The fixed point

For a link `e` let `a_e` be the sum of `D(y)|T(y)|` over the `y ∋ e` that are a single plaquette with fluxes `±1`, so `D(y) = 4`, and `b_e` the sum over all other `y ∋ e`; for
these `D(y) ≥ 6`. *Claim: if for some `R ≥ 0`*

`4κ (q⁴ - 1) + 2κM (3κ + 2R) ≤ R`, *with* `σ = κ + R/4 ≤ 0.4` *in* (1),                                      (2)

*then the equation has a solution with `a_e + b_e ≤ 4κ + R` and `b_e ≤ R` for all `e`.*

Iterate from `T = 0`, with absolute values of all terms, and assume the two bounds. Then `∑_{y ∋ e}|T(y)| ≤ (a_e + b_e)/4 ≤ σ`. Consider
`∑_{x ∋ e} D(x)|T(x)|` for the next iterate.

- *Plaquettes `p ∋ e`.* There are at most two, with two signs. The terms without creators give the single plaquettes, `4κ` in total and in `a_e`. The
  others give at most `4κ(q⁴ - 1)` by (A).
- *Plaquettes `p ∌ e`.* Then `x ∋ e` requires a creator `y ∋ e` that meets `p`. By (B) and the lemma this is at most `2κM ∑_{y ∋ e} (2n(y) - 5)|T(y)|`. For a single plaquette with fluxes
  `±1` the factor is `3 = (3/4) D(y)`, and always `2n - 5 ≤ 2 D(y)`. So it is at most `2κM((3/4) a_e + 2 b_e) ≤ 2κM(3κ + 2R)`.

So the bounds hold for the next iterate. The iterates of the majorant increase and are bounded, so they converge, and with them the
series for `T`. ∎

*Numbers.* For `κ = 1/19` and `R = 3/10` condition (2) holds, checked with rational arithmetic; `σ < 0.1277`, `κM < 0.0989`, `4 - 10κM > 3.01`. (2) is monotone in
`κ`, so it holds for all smaller `κ`. The largest `κ` that (2) allows is `1/18.99`.

### The gap

Let `A = e^(-S)(H - E)e^S`, so `A|0> = 0`. For a closed `x ≠ 0`, `A|x> = [A, a†_x]|0>`, and `[e^(-S) D e^S, a†_x] = D(x) a†_x`, so

`A|x> = D(x)|x> - κ ∑_{p meets x} ∑_± [e^(-S_p) U_p^± e^(S_p), a†_x]|0>`.

The two terms of the commutator are those of (B) with `x` on the right and on the left, without the factor `|T(x)|`. By the lemma

`‖A|x> - D(x)|x>‖₁ ≤ 2κM (2n(x) - 3)`.

Let `z < 4 - 10κM`. For `n = n(x) ≥ 4` and `D(x) ≥ n`, `2κM(2n - 3) < D(x) - z`: at `n = 4` this is the choice of `z`, and from `n` to `n + 1` the right side grows by at least `1` and
the left side by `4κM < 1`. For fixed `L` the supremum over `x` of `2κM(2n(x) - 3)/(D(x) - z)` is less than one, since `n(x)` is bounded and `D(x) → ∞`. So `A - z` is injective on
the summable functions modulo `|0>`.

`H` has compact resolvent for fixed `L`. Let `Hψ = (E + z)ψ`, `ψ ≠ 0`. From `(D - E - z)ψ = κ∑_p (U_p + U_p†)ψ` the function `ψ` decays faster than every exponential in the
heights, so `ψ` and `Dψ` are summable. `S` is bounded on summable functions and nilpotent. So `χ = e^(-S)ψ` is summable with `(A - z)χ = 0`; hence `χ` is a multiple of `|0>`, and
`z = 0`. So `E` is a simple eigenvalue and the only one below `E + 4 - 10κM`. ∎

**Checks by computer**, not part of the proof. The lemma: all heights in `{-1, 0, 1}` on `3 × 3` and `2 × 4` plaquettes and in `{-2, …, 2}` on `2 × 3`. Exact diagonalization with a
cutoff of the heights, `2 × 3` and `2 × 4` plaquettes, `g⁴ = 19, 20, 40`: the largest `∑_{y ∋ e} D|T|` is `0.238` at `g⁴ = 19`, the bound is `0.51`. The gap in units of `g²/2` is
between `3.99` and `4.01` for up to `3 × 3` plaquettes at `g⁴ ≥ 17.5`, and `3.57` for `3 × 3` plaquettes at `g⁴ = 1` with heights in `{-1, 0, 1}`. So `19` comes from the
estimates and not from the model.

### How much further can this go?

- The same expansion with the first few loops treated exactly and the rest by (B) should give a smaller constant. This is a finite computation; we did not do it, and give no number.
- **It cannot reach small `g`.** For `κ → ∞` the ground state is not near `|0>`.
- *Dobrushin's criterion, one plaquette at a time, fails at every `κ > 0`* in the form uniform in the neighbours: if the neighbouring heights add up to `2` at all times, the heights
  `0` and `1` of the plaquette have the same energy, and the response to the neighbours is of order `1/κ`. Such neighbours are rare, but the criterion does not see this.
- *Gaussian comparison.* The energy of a block of height one is its perimeter, and for real heights the model is massless. An argument that uses only the quadratic
  form cannot give a gap; the integers have to enter.
- *Criteria for frustration-free Hamiltonians* do not apply directly: the ground state does not minimize the terms of `H` separately.

## 2. Theorem 2: which statement about the heights gives the gap

Let `<·>` be the stationary process of the ground state, `P(h(0) = h, h(t) = h') = Ω(h) <h|e^(-t(H-E))|h'> Ω(h')`, with `Ω > 0`.

**Theorem 2.** For every `g ≠ 0` and `L ≥ 2`, `<h_p(0) h_q(t)> ≥ 0`, and the gap of `H` without static charges is the rate of decay of `∑_{p,q} <h_p(0) h_q(t)>` for `t → ∞`. So
**a gap `m` uniform in `L` is equivalent to**

`∑_{p,q} <h_p(0) h_q(t)> ≤ C_L e^(-mt)` **for all `t ≥ 0`, with `m` independent of `L`; `C_L` may depend on `L` in any way.**

**Lean statements.** The Hamiltonian in the library is `g²/2` times the operator in Section 0. Both the energy gap and the decay rate
are in these physical units. A square with `L` vertices per side has `L − 1` plaquettes per side. In the namespace `LGT.CompactQED`,

* [`RectangleSystem.heightLaw_sum`](../../LGTLean/Examples/CompactQEDHeightLaw.lean) gives the probability formula for the sum above.
* [`RectangleSystem.height_gap`](../../LGTLean/Examples/CompactQEDHeightGap.lean) gives its positive leading coefficient. The same file
  proves `uniform_gap_iff_height_decay` for squares of all sizes.
* [`RectangleSystem.act_iff`](../../LGTLean/Examples/CompactQEDHeightOperator.lean) identifies the action on the real and imaginary parts
  of a complex wave function supported on closed fluxes.
* [`exists_height_gap`](../../LGTLean/Examples/CompactQEDHeightSector.lean) identifies the decay rate with the greatest constant in the
  variational gap inequality on that sector. The proof gives no volume-independent positive rate at weak coupling.

*Proof.* The weights of the path measure are products of `exp(-ε(h_p - h_q)²)`, for neighbours at equal times, and of the kernels of `exp(εκ(U + U†))`, for one plaquette at consecutive times. The
latter are `I_{|n|}(2εκ)`, `n` the difference of the heights, and `I_n² ≥ I_{n-1} I_{n+1}`. Both are log-concave functions of a difference, so the weights are log-supermodular, and the
FKG inequality holds for the path measure and, by a limit, for the law of `(h(0), h(t))`. By symmetry `<h_p> = 0`, and the first claim follows. If `|f(h) - f(h')| ≤ ∑ c_p |h_p - h'_p|`, then
`f̂ ± f` are increasing, `f̂ = ∑ c_p h_p`. FKG for the pairs `(f̂ + f, f̂ - f)` and `(f̂ - f, f̂ + f)` at the times `0` and `t`, added, gives
`Cov(f(h(0)), f(h(t))) ≤ ∑ c_p c_q <h_p(0) h_q(t)>`. For finitely supported `f` the left side is `<fΩ, e^(-t(H-E)) fΩ> - <Ω, fΩ>²`. The vectors `fΩ` are dense, since `Ω` vanishes nowhere. By the
spectral theorem the spectrum above `E` starts at the rate of decay or higher. The converse is the spectral theorem for the vector `∑_p h_p Ω`. ∎

So no other observables have to be controlled. *Check by computer:* on up to `2 × 3` plaquettes at `g⁴ = 20, 2, 0.5, 0.2` the first excited state has a nonzero overlap with `∑_p h_p Ω`.

## 3. Small `g`: what is known, and what is missing

### Known, from sources that were opened

- **Göpfert and Mack**, *Proof of confinement of static quarks in 3-dimensional U(1) lattice gauge theory for all values of the coupling constant*, preprint DESY 81-036 (1981), published in Commun. Math. Phys. 82
  (1982) 545. The preprint was read in part, as a scan hosted by INSPIRE. The model is `∑ exp(-(1/2β) ∑ (∇n)²)`, `n` in `2πℤ` on the lattice `(aℤ)³`, with the **same** coupling in the three directions.
  - Theorem 1: string tension at least `c m_D β⁻¹` for `β/a` sufficiently large. Corollary 2: it is positive at all couplings, by monotonicity.
  - Page 60: the decay of the correlation of two loops "determines the glue-ball mass", which "is asymptotically bounded from below by `m_D`. The details are left to the reader." This follows
    Lemmas 15 and 16, which are for `β/a` sufficiently large.
  - Page 12: "we do not have the region of intermediate `β/a` under control, except for some pieces of information that rely on correlation inequalities".
  - **So this text does not contain a mass gap at every coupling.** Lammers and Ott, arXiv:2101.05139, introduction, cite the paper for exponential decay "at all temperatures", and Nissim, arXiv:2510.22788v1, for a mass
    gap at all `β`. We found no support for this in the pages that we read. The monotonicity that gives Corollary 2 is for the string tension. The published version was not compared.
- **Tomar**, arXiv:2611.38488v1: the area law for Wilson loops with the Wilson action at every coupling. Section 1.2 states that the expansions of Göpfert and Mack use the Gaussian form of the dual weight
  and do not apply to the Wilson action as they stand.
- **Fröhlich and Spencer**, Commun. Math. Phys. 81 (1981) 527, abstract only: a Kosterlitz–Thouless transition in *two* dimensions, also for the solid-on-solid model. Heights in two Euclidean dimensions have a rough phase. Our heights live in
  three, so this phase is not the obstacle. Their paper in volume 83, page 411, abstract only, has the massless phase of the `U(1)` theory in *four* dimensions.

### `H` as a limit of Villain models

The Wilson form of the plaquette term is not the obstacle. For a step `ε` of time, now in the original units, let the dual weight be

`∏_t exp(-ε (g²/2) ∑ (h_p - h_q)²) ∏_p r^((h_p(t+ε) - h_p(t))²)`, `r = ε/(2g²)`.

This is an anisotropic Villain model: both weights are Gaussian. A jump by `±1` in one step has the weight `ε/(2g²)`, as in `H`, and jumps by `n`, `|n| ≥ 2`, have `O(ε⁴)`, so that they disappear as `ε → 0`. For fixed `L` the
transfer matrix to the power `t/ε` converges to `e^(-tH)`, by Trotter's formula. (*Check by computer* for one plaquette: the error is of order `ε`.)

### Why the expansion does not pass to this limit as it stands

The Gaussian form has the stiffness `J_t = 2 log(1/r) = 2 log(2g²/ε)` in time and `J_s = ε g²` in space. The expansion starts from the Coulomb gas with the covariance `C` of this form, and the
fugacity of a unit charge is `exp(-2π² C(0))`. For `ε → 0`

`C(0) ≈ (1/(2 √(J_t J_s))) ∫ d²k/(2π)² (∑_i (2 - 2 cos k_i))^(-1/2)`, about `0.32 (ε g² J_t)^(-1/2)`.

So the fugacity vanishes faster than every power of `ε`, also after division by `ε` for the number of steps in a unit of time. The bare Debye mass tends to zero, and a bound of the
mass in terms of it, as for the isotropic model, is empty in the limit. **This is not evidence against a gap.** Closely spaced charges at short times are not dilute, and they change the stiffness from `J_t` to a finite one. The
expansion has to begin after they are summed.

### The missing estimates, exactly

Let `τ > 0` be a time that depends on `g` only.

1. **The short-time problem.** Show for some `τ` and all small `g`, for every `L`, that the kernel of `e^(-τH)` in the heights is

   `<h|e^(-τH)|h'> = e^(-Q(h, h')) (1 + ∑ over connected sets of local activities)`,

   with `Q` the positive quadratic form of the lattice Maxwell theory for the time `τ`, and with activities that are small, decay exponentially in the size of the set, uniformly in `L`, and are controlled for **large** gradients of `h`. For large gradients
   the kernel is not Gaussian: a jump by `n` costs about `n log n` and not `n²`. This is where the anisotropic model differs from the isotropic one.
2. **The infrared problem.** With 1 as input in place of the exact Gaussian weight, carry out the iterated Mayer expansion and the expansion around the minima, as in Göpfert and Mack and in Brydges and Federbush, on the lattice with spacing `τ` in time, and
   prove `<h_p(0) h_q(t)> ≤ C_L e^(-mt)`, `m = m(g) > 0`. By Theorem 2 this one function suffices, and the constant may depend on `L`. The boundary has height zero, and not the Gaussian heat bath of their paper. The expected `m` is exponentially small in `1/g²`.
3. **The intermediate couplings.** Even with 1 and 2 there remains an interval `g₀ ≤ g ≤ 19^(1/4)` on which no expansion is known. Two ways:
   - a criterion on a finite block of space and time that implies decay, and that a computer can check on a compact interval of `g`. By FKG the monotone coupling is available; the difficulty is that the heights are unbounded, so
     there is no largest boundary condition;
   - a monotonicity of the decay rate in `g`. This would make 3 unnecessary. We know no such inequality. Correlation inequalities of this kind for the string tension exist in the Euclidean model (Corollary 2 above).

## 4. Consequences

- With Theorem 1 the area law of `area_law_result.md` (`LGT.CompactQED.exists_fluxEntropy_le`) has no hypothesis for `g⁴ ≥ 19`. In Lean this
  holds for `g⁴ ≥ 21` (`LGT.CompactQED.exists_fluxEntropy_le_of_le`). The hypothesis of the theorems on compact QED is the gap **without static charges**, which is what
  Theorem 1 gives.
- The expansion for the area law itself, with an explicit constant, is still at `g⁴ ≥ 640 e`.
- A gap at every coupling, and with it an area law without a hypothesis, is **open**. Item 3 is needed in any case.

## 5. The formalization

For Theorem 1 itself, `g⁴ ≥ 19`, the parts to add are the lemma (four corners), (A), (B), and the fixed point with two sums `a`, `b`. The rest is close to `LGTLean/Reduction/ProductVacuum/`, but with creators labelled by closed fluxes, and with the bound for one plaquette counted by
terms in place of norms of exponentials. A cutoff of the fluxes can be kept: the estimates do not see it, and the limit is that of `LGTLean/Examples/CompactQEDStrongCouplingGap.lean`.

**The version in Lean, `g⁴ ≥ 21`** (`LGTLean/Reduction/ProductVacuum/{ShiftBound,ShiftGap}.lean`; there (A) and (B) are proved by a weight that is followed through `e^S` one link at a time, and the constants differ slightly). The counting lemma and the splitting into `a` and `b` are not needed. With at most `2n(y) ≤ 2 D(y)` plaquettes that meet `y`, the bound
`∑_{y ∋ e} D(y)|T(y)| ≤ 4κ + R` alone reproduces itself if

`4κ (q⁴ - 1) + 4κM (4κ + R) ≤ R`, `σ = κ + R/4`,

and the gap is at least `(g²/2)(4 - 16 κM)`. For `κ = 1/21`, `R = 3/10` this holds (rational arithmetic), with `κM < 0.0876`, so the gap is at least `1.29 g²`. The only property of closed fluxes that enters is `D(y) ≥ 4`. The
comparison of `4κM n(x)` with `D(x) - z` uses `4κM < 1`, as before.
