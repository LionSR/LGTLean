# How low can a shallow circuit push the energy?

On the square torus take any nontrivial finite group of order $q$.
Let $H$ count the failed flatness and gauge tests, each with weight one.
This is the [original two-field Hamiltonian](../../LGTLean/Models/PureGauge/Double/Checks.lean)
at $(0,1,1,0)$ on the full space of links. The probability of $H\le k$
means the expectation of the actual spectral projection.

## Lower bound for nonadaptive channels

Start with a separable mixture of trace one and apply a nonadaptive circuit of
depth $d$ and gate diameter at most $t$, measured between link origins.
Input registers and environments may have arbitrary finite dimension.
Put

$$
 m=\left\lfloor\frac L{8td+5}\right\rfloor^2.
$$

[`Annular.area`][area] and [`Annular.energy`][energy] give

$$
 \Pr[H=0]\le (2/3)^m,\qquad \mathbb E H\ge m/3,\qquad
 z^k\Pr[H\le k]\le ((2+z)/3)^m \quad(0\le z\le1).
$$

At $z=1/2$ the last bound is $2^k(5/6)^m$ on the probability.
The exponent counts two-dimensional patches. The argument uses neither
a factor depending on the ground-space dimension nor an abelian character.

1. In a flat patch two paths with shared endpoints give the same transport.
   A diagonal phase distinguishes the transports, using a bijection of the
   group with roots of unity. A gauge average at one endpoint annihilates
   the twisted vector. [The local obstruction][local] only requires the
   checks in the patch.
2. A [geometric packing][area] keeps the backward cones of different
   patches disjoint. Within a patch the two paths and the gauge test have
   no common input in their three cones. This bounds the probability of
   passing on any $j$ selected patches by $(2/3)^j$. The proof works after
   local dilation, with the environment retained.
3. Expanding the generating function of the number of bad patches uses
   all these subset bounds with nonnegative coefficients. Every bad patch
   costs at least one unit of energy. This step applies more generally to
   [commuting projection tests](../../LGTLean/Net/Syndrome/).

## Constructive bound and exact law

Partition each axis into intervals of length $r$, including the remaining
short interval if needed. Pin one root per rectangle. There are
$s=\lceil L/r\rceil^2$ roots. A reversible forest circuit applied to a
product vector makes a uniform pure gauge state with the gauge variables
fixed at the roots. Each plaquette passes. [`Forest.guarantees`][guarantees]
gives the entire output energy distribution

$$
 \Pr[H=k]=\binom{s}{k}\frac{(q-1)^k+(q-1)(-1)^k}{q^s},
 \qquad 0\le k\le s.
$$

Thus $\Pr[H=0]=q^{1-s}$ and $\Pr[H=1]=0$. The mean is zero for one
root and $s(1-1/q)$ otherwise. The [pinned-state law][pinned] holds on
any finite connected lattice with a nonempty set of pins. Averaging at
each pin releases it with a known normalization. The last pin is redundant.
These joint moments determine the law without choosing an irrep basis.

The [integer check on a 2 by 2 torus](../conjectures/numerics/double_pins.py)
applies each star average to the oriented links for all 15 nonempty pin sets
in each of $S_3$, the dihedral group of order eight and $S_4$. The identity
configuration has a gauge orbit of size $q^3$, so the calculation stays
inside that orbit. Running the script with Python 3 checks every probability
using the standard library.

| Circuit using physical links | Diameter | Depth at most | Gate count at most |
|---|---|---|---|
| [Nearest pair gates][pairs] | 1 | $2r+2$ | $3L^2+s$ |
| [Longer pair gates][pairs] | $t\ge1$ | $4(\lfloor\log_2\min(r,t)\rfloor+\lceil r/t\rceil)+2$ | $4L^2$ |
| [Block gates][blocks], $r=p b$ | $2p$ | $2b$ | $2\lceil L/p\rceil^2$ |

## Optimal cutoffs with block gates

Allow any gate of diameter at most $t\ge1$. At depth $d\ge2$ let $k$
be the least energy cutoff achievable with probability $F\in[1/2,1]$
by a nonadaptive channel. Let $u$ be the least cutoff achievable with
certainty by a unitary circuit on the physical registers. The
[formal optimization theorem][scaling] gives

$$
 L^2 < 9(k+1)(8td+5)^2,\qquad k\le u,\qquad
 u(td)^2 < (9L+td)^2 .
$$

In the regime $1\ll td\ll L$ both cutoff energies therefore scale as
$L^2/(td)^2$. The constructive direction uses a root spacing
[at least $td/9$][budget]. It fits within $4L^2$ gates when $t=1$ and
$2\lceil L/\lfloor t/2\rfloor\rceil^2$ gates otherwise.

The same construction [turns a probability bound into certainty][boost].
If a range-$t$ protocol of depth $d$ gives $H\le k$ with probability at
least $2^{-n-1}$, a physical unitary of the same range and depth at most
$192d+42$ gives $H\le k+n$ with certainty. The replacement targets the
energy bound, without reproducing the channel output.
For code weight alone [`optimum_code`][code] compares the two minimum
depths at every common threshold with constants depending only on $q$.
These comparisons leave adaptive feed-forward outside the depth model.
See [total operation bounds](double_circuits.md) for the adaptive case.

[area]: ../../LGTLean/Models/PureGauge/Double/Annulus/Area.lean
[energy]: ../../LGTLean/Models/PureGauge/Double/Annulus/Energy.lean
[local]: ../../LGTLean/Realization/Annulus/Criterion.lean
[guarantees]: ../../LGTLean/Models/PureGauge/Double/Forest/Guarantees.lean
[pinned]: ../../LGTLean/Models/PureGauge/Double/Pinned/Energy.lean
[pairs]: ../../LGTLean/Models/PureGauge/Double/Forest/Pairs.lean
[blocks]: ../../LGTLean/Models/PureGauge/Double/Forest/Blocks.lean
[budget]: ../../LGTLean/Models/PureGauge/Double/Forest/Budget.lean
[scaling]: ../../LGTLean/Models/PureGauge/Double/Forest/Scaling.lean
[boost]: ../../LGTLean/Models/PureGauge/Double/Forest/Amplification.lean
[code]: ../../LGTLean/Models/PureGauge/Double/Forest/Match.lean
