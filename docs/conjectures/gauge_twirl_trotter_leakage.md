# Gauge transformations between Trotter layers do not raise the order of the gauge violation

Source: Lee and Choi, arXiv:2606.20242v1, file `CTEM.tex`; the discussion uses Figs. 3 and 4. The candidate and
the first analysis (an exact average only removes the interference between layers) are due to another session of
this project. Status: the statements on the exact average and on the angle sets are proved in Lean; the 8-qubit example is
an exact computation outside Lean.

## The claims

The source inserts gauge transformations e^{−iG·a} between Trotter layers and averages the measured values.
- Line 334: "a carefully chosen minimal set of discrete angles is sufficient to exactly evaluate the integral. This
  efficient averaging effectively projects out the gauge-violating Trotter errors layer-by-layer."
- Line 384: ⟨G_i⟩ is O(t^{4.5}) for the plain circuit and O(t^{6.9–7.1}) with twirling.
- Line 417: "the post-processing strictly eliminates inter-irrep contributions, it prevents the wavefunction from
  leaking into unphysical irrep subspaces at any time scale."

## Verdicts

| Claim | Verdict |
|---|---|
| The average removes the leakage, at any time scale | false, for the exact average over the group |
| The exact average raises the order in t | false for the probability of leaving G = 0, for every circuit |
| The four angle sets evaluate the integral exactly | false |
| The violation in the example is of higher order with the four sets | true for some gate divisions and initial states, not for all; where it is true, it is not due to averaging |

## In Lean

Directory `LGTLean/Examples/GaugeTwirl/`, namespace `LGT.GaugeTwirl`. The gauge group is U(1)ⁿ with normalized Haar measure, the
insertions are e^{−iG·a} with G_i of integer eigenvalues, there are m insertions between m + 1 arbitrary linear layers, and the
average is the integral over all insertions at once. Unitarity of the layers and invariance of ψ are not needed.

| Statement | Declaration |
|---|---|
| q̄ = ∑ over sequences of sectors | `Sectors.average_leak` |
| q̄ = 0 if and only if q(a) = 0 for all a (a = 0: `Sectors.leak_zero`) | `Sectors.average_leak_eq_zero_iff` |
| q(0) ≤ K^m q̄ | `Sectors.plainLeak_le` |
| q(0) = O(q̄) along any filter, for layers and states depending on a parameter: no gain in the order in t | `Sectors.plainLeak_isBigO` |
| The source's four sets give the phase −1 on (−2, 2, 0, 0); average −1, integral 0 | `phase_sourceAngles`, `average_sourceAngles_ne_integral` |

Not in Lean: point 3 of the next section, and the coefficients of the 8-qubit example.

## Proof for the exact average

V is any unitary layer, ψ a gauge-invariant state, Π_s the projections on the joint eigenspaces of the G_i, Q = 1 − Π_0.
For M layers and angles a, let q(a) = ‖Q V e^{−iG·a_{M−1}} V ⋯ e^{−iG·a_1} V ψ‖². This is the probability of leaving the
physical space.

1. q(a) ≥ 0. So the average of q is zero only if q(a) = 0 for almost all a, hence for all a by continuity, a = 0 included.
   The average removes the leakage only if there is none.
2. The exact average is q̄ = ∑ ‖Q V Π_{s_{M−1}} V ⋯ Π_{s_1} V ψ‖², over all sequences of sectors. The plain circuit has the
   square of the norm of the sum of the same vectors. With K sectors, Cauchy–Schwarz gives **q(0) ≤ K^{M−1} q̄**. So
   q̄ is never of higher order in t than q(0), for every state, circuit and time. The same holds for a finite set of angles
   which contains a = 0, with the number of circuits as the constant.
3. Let V(0) = 1, Π_s V(τ) Π_0 = O(τ^k) with k ≥ 1, and Π_s V(τ) ψ = τ^k A_s + O(τ^{k+1}) with A_s ≠ 0. Then the M layers
   contribute the same leading vector. The plain circuit has M²‖A_s‖²τ^{2k}, the exact average M‖A_s‖²τ^{2k}. The
   gain is the factor 1/M. The last layer is never averaged, and for M = 1 nothing changes.

The average error operator Ē of the source does commute with the group. But the measured value is quadratic in the
circuit, and the terms E†OE are not controlled by Ē. The source's own formula for the quadratic term keeps the
contribution of O = Q.

## The four angle sets

They are a_1 = (π/4)(1, 3, 5, 7) and its cyclic shifts, so a_{j+1} = a_j + (π/2)(1, 1, 1, 1) modulo 2π. Averaging over them
gives the phase e^{−i s·a} of a sector s the value 0 if ∑_i s_i is not a multiple of 4. If ∑_i s_i = 0 all four phases are equal.
**For s = (−2, 2, 0, 0) the average is −1, and the integral is 0.** For s = ±(2, 2, 0, 0), where ∑_i s_i = ±4,
all four phases are +1, so nothing is removed there either.

∑_i G_i = ½ ∑_i S^z_i + const. If every gate conserves the matter charge, the four circuits therefore have identical
outcomes, and averaging does nothing. What acts is one fixed phase −1 on the leakage of the first layer into the sectors
(−2, 2, 0, 0) and its translates, which cancels the leakage of the second layer: a coherent echo.

## Exact example: the source's circuit

`scripts/numerics/check_gauge_twirl_leakage.py` computes the power series in t over ℚ(i), without floating-point numbers, for the
8-qubit circuit V(t/2) e^{−iG·a} V(t/2). An independent floating-point simulation agrees.

- *Read from Fig. 3:* the order H₁ odd, H₁ even, H₂ odd, H₂ even, H₃.
- *Our reading:* H₁ = ∑ τ^x (S^xS^x + S^yS^y), H₂ = ∑ τ^y (S^yS^x − S^xS^y), H₃ = H_E + H_m. This is the division suggested by the way
  H_F is written.
- *Not given in the source:* the initial state. All seven gauge-invariant product states are run.

Probability of leaving G = 0. States are written as (S₁, τ_{3/2}, S₂, …), 0 for Z = +1; terms are complete up to t⁶:

| Initial state | plain | exact average | four sets |
|---|---|---|---|
| 01001111, 11110100 | 8t⁴ − (340/3)t⁶ | 4t⁴ − (170/3)t⁶ | 4t⁶ |
| 00101100, 11000010 | 8t⁴ − (724/3)t⁶ | 4t⁴ − (362/3)t⁶ | 4t⁶ |
| 00100010 | 208t⁶ | 120t⁶ | 32t⁶ |
| 01110111 | 80t⁶ | 56t⁶ | 32t⁶ |
| 11001100 | 272t⁶ | 168t⁶ | 64t⁶ |

In the first two rows ⟨G₁⟩ is −8t⁴, −4t⁴ and −8t⁶ at leading order. So the four sets differ from the integral which they
are said to evaluate already at order t⁴, and the exact average has the order of the plain circuit. In all rows the four
circuits have identical outcomes.

With H₁ and H₂ divided in the two other possible ways (`--all`), the four sets leave the order t⁴ unchanged for some
initial states (4t⁴ against 8t⁴ for 00100010, 8t⁴ against 16t⁴ for 11001100). So the gain in order is not a property of the four sets.

## Limits

The values of Fig. 4 are not reproduced. For t = 0.1 it shows about 4.5·10⁻⁴ (plain) and 3–4·10⁻⁵ (twirled) at all four sites. The
product states and the uniform superposition of them give plain values between 0.3·10⁻⁴ and 8.6·10⁻⁴ in modulus. All values
in the figure are positive, while ∑_i⟨G_i⟩ = 0 in our reading, so the figure shows moduli or a different circuit. The
plotted points of the plain circuit, read off the figure (about 2.7·10⁻⁵, 1.06·10⁻⁴ and 4.46·10⁻⁴ at t = 0.05, 0.07 and 0.1 for G₁), have
ratios close to t⁴; the fitted curve with the exponent 4.52 lies below the points in between.
The verdicts on the exact average and on the angle sets do not depend on these points.
