# Local indistinguishability on macroscopic squares

Consider the two-field toric code on the $L\times L$ torus in the
[conventions of the field diagram](../conjectures/z2_two_fields.md).
Let $\ell$ be the critical ratio on the first axis. For $b,J>0$ fix
$0\le\kappa_0<\ell b/2$. There is $h_0>0$ such that for all large $L$,
$|\kappa|\le\kappa_0$ and $|h|\le h_0$, the four low levels lie within
$C e^{-cL}$ of a common energy and have a uniform gap above them.
Let $W$ be their span and $P$ its orthogonal projection.

**A region can occupy an arbitrarily large fixed fraction of the torus.**
For $0<\eta\le1$, $\eta L\ge8$, take any square of side parameter
$r\le(1-\eta)L$, anywhere on the torus, including across a seam.
For every operator $O$ on those links there exists a scalar $m$ with

$$
 \|P O P-mP\|\le
 \|O\| A_\eta \exp\left(-a_\eta\frac{L}{1+\log(1+L)}\right).
$$

The constants are uniform over the field rectangle and over positions,
side lengths and choices of operator. The dimension of the local operator
algebra does not enter the bound. The matrix norm formulation is
`ScalarCompression`, a bound on all pairs of vectors in $W$. The
specialization to matrix elements is [`exists_uniformMacroscopicOrder`][z2].
For the toric code, [Theorem E′](../conjectures/z2_two_fields.md) gives
a stronger exponential rate on macroscopic squares. The flow estimate here
also controls separated regions, readout and preparation for the same band.

* [`exists_twoFieldCodes`][abelian] proves the result for every nontrivial
  finite abelian group $G$ of order $q$, with $q^2$ low levels. The fields
  range over $0\le a\le a'<\lambda b$, $0\le h\le h_0$, for $a'>0$ in
  the [projector convention](../conjectures/abelian_groups_topological_order.md).
  Here a square means links whose source coordinates run from $0$ to $r$
  relative to a translate. The earlier entrywise estimate grew exponentially
  in the number of links.
* [`exists_codeRectangle`][rectangle] includes both signs in the toric code
  and the dual rectangle obtained by exchanging the two fields and $b,J$.
  [`exists_higgsMacroscopicOrder`][higgs] covers the physical states of
  the $\mathbb Z_2$ gauge theory with Higgs matter on both rectangles.
  For matter and link operators the square condition is $r+1+\eta L\le L$.
  One extra step covers the support after fixing the gauge.

## From a gap to a support estimate

The starting input is the uniform gap along the straight ray from zero
fields. The [transport proof][transport] uses a unitary limit of products
of small steps. To second order in the step size, the unitary step
agrees with a filtered intertwiner on the low space. Accumulated leakage
goes to zero. This works for the whole band and allows level crossings
inside it.

The [balanced kernel][kernel] multiplies two spectral filters in time
and normalizes at zero frequency. One factor controls moments uniformly
in a tunable integer $p$, the other gives spatial decay on scale
$r^{p/(p+1)}/p$. Uniform control of the generator strength matters
because this strength enters an exponential in the propagation bound.
[AdaptiveCost.lean][cost] bounds the remaining prefactor by a constant
times $p^3$. Choosing $p=1+\lfloor\log(1+r)\rfloor$ yields the common
error function $f(r)=A\exp(-a r/(1+\log(1+r)))$.

At zero fields, two holonomy tests and two winding translations on a
cross act on the $q^2$ states. Pulling a local observable back along the
flow makes its commutators with this algebra small. A local conditional
expectation replaces it by an operator off the cross. Its compression
is exactly scalar by the zero-field orbit argument. [AdaptiveOrder.lean][order]
gives two complementary bounds, each multiplied by $\|O\|$.

| Support | Error |
|---|---|
| At least $r$ from a winding cross | $L f(r)$ |
| Any $m$ links with $4m(2r-1)\le L$, $r\ge1$ | $(m/L) f(r)$ |

The second estimate averages the cost over cuts and works for disconnected
sets. At tolerance $\varepsilon>0$ a buffer $R$ with $L f(R)\le\varepsilon$
suffices. One explicit bound is $R\le1+4x(1+\log(1+x))$ where
$x=\max(0,\log(AL/\varepsilon))/a$. Hence a square of side parameter
$L-2R-2$ works, whenever nonnegative.

## Detection and coherent recovery

Write $d_\varepsilon$ for the smallest cardinality of a support
carrying a norm-at-most-one operator whose compression fails the
$\varepsilon$ test. For $0<\varepsilon<1/2$, with $B$ a constant
depending on the gap and the interaction bounds,
[AdaptiveReadout.lean][readout] proves

$$
 \varepsilon L/B<d_\varepsilon\le 2(2R-1)L .
$$

The upper bound uses a dressed winding transition. For **both logical
variables at once**, a cross with at most $4(2R-1)L$ links suffices.
The decoder has an isometric implementation that takes an orthonormal
basis of the band to logical labels tensored with a common residual
vector, with norm error at most $\varepsilon$ uniformly on superpositions.
[`Decodes.with_noise`][decoder] includes an arbitrary finite reference
and trace-preserving Kraus noise on the discarded links.
Any such decoder on $K$ needs $B |K|\ge(1-2\varepsilon^2)L$.
Thus for fixed small error both sizes are between order $L$ and order
$L\log L\log\log L$.

For known erasures [`readout_size`][avoid] gives a separate bound.
At fixed $p\ge1$ one can avoid any sufficiently small constant times
$L$ specified links and use $O(L(\log L)^{1+1/p})$ other links.
The result bounds the support of a coherent decoder. Its gate count
is not specified.

## Preparation

For normalized $y\in W$ and a unit vector $x$ with exactly factorized
correlations beyond distance $d$, [Fidelity.lean][fidelity] gives

$$
 |\langle x,y\rangle|^2 \le
 q^2 \exp\left(-\frac{L}{80(d+\mathrm{depthOffset}(L))}\right),
 \qquad \mathrm{depthOffset}(L)=O((1+\log(1+L))^2).
$$

The proof [packs parallel loops recursively][dyadic]. At each merge
the two previous errors multiply up to a prescribed correlation error.
The buffer increases with the merge level. This keeps a linear number
of tests up to the indicated logarithmic cost. A depth $D$ circuit
with gate diameter $s$ on product input has $d=2Ds$ in the matrix
formulation. In the toric code circuit convention [`exists_linearDepth`][depth]
gives squared overlap strictly below any fixed $\varepsilon>0$ for
all large $L$ whenever

$$
 Ds\le L/(16(1+|80\log(4/\varepsilon)|)).
$$

## Preparation at the proved scale

For either signed toric-code rectangle and any fixed squared fidelity
$0<F<1$, [`exists_optimalCircuits`](../../LGTLean/Examples/Z2Square/Preparation.lean)
gives matching depth and gate-count bounds for **every** normalized
superposition of the four levels. For all sufficiently large $L$ and
square gates of side $s$ between the explicit `squareThreshold` and $L$,
[`OptimalCircuits`](../../LGTLean/Examples/Z2Square/PreparationScales.lean)
bounds the least depth $D$ and gate count $N$ by

$$
 c(F)L < D s \le 68L,\qquad L^2<72Ns^2,\qquad Ns^2\le848L^2 .
$$

One circuit attains both upper bounds on the original links. The
[diameter estimate](../../LGTLean/Examples/AbelianFlow/EncodingOverhead.lean)
is $O(\log L\log\log L)$ at fixed accuracy, including polynomially small
error targets. It does not give a two-link construction at nonzero fields.

For finite abelian groups the [channel theorem](../../LGTLean/Examples/AbelianFlow/ChannelPreparation.lean)
concerns any nonzero subspace of the dressed band. Fix a lower bound $f>0$
on projection weight, $f\le F<1$, and $2\theta<1-\sqrt{1-f}$. At large
enough size, for diameter $t$ from the stated dressing threshold to $L$,
the minimum nonadaptive channel depth $d$ from a separable input and the
minimum physical unitary depth $u$ obey

$$
 \theta L< dt\le ut\le 34 L .
$$

The lower bound holds at every diameter, including for weight one. It uses
approximate privacy of the complements of thick crosses, with the discarded
environment included. A [separate operation-count bound](../../LGTLean/Examples/AbelianFlow/AdaptiveMixtures.lean)
allows adaptive choices, with a support condition on each selected branch.

At zero fields [finite group circuits](double_circuits.md) also apply to
nonabelian groups, with sharper results for [low-energy tails](double_energy.md).

These are fixed-spacing statements. The width $h_0$ is existential.
The interior transition curve, a purely exponential estimate for general
finite abelian groups and the optimal interacting readout size remain open here.

[z2]: ../../LGTLean/Examples/Z2Square/CodeSquares.lean
[rectangle]: ../../LGTLean/Examples/Z2Square/CodeRectangle.lean
[higgs]: ../../LGTLean/Examples/Z2Square/MacroscopicHiggs.lean
[abelian]: ../../LGTLean/Examples/AbelianFlow/TwoFields.lean
[transport]: ../../LGTLean/Net/SpectralFlow/Transport.lean
[kernel]: ../../LGTLean/Net/SpectralFlow/BalancedKernel.lean
[cost]: ../../LGTLean/Examples/AbelianFlow/AdaptiveCost.lean
[order]: ../../LGTLean/Examples/AbelianFlow/AdaptiveOrder.lean
[readout]: ../../LGTLean/Examples/AbelianFlow/AdaptiveReadout.lean
[decoder]: ../../LGTLean/Net/SpectralFlow/Decoder.lean
[avoid]: ../../LGTLean/Examples/AbelianFlow/ReadoutSize.lean
[fidelity]: ../../LGTLean/Examples/AbelianFlow/Fidelity.lean
[dyadic]: ../../LGTLean/Net/SpectralFlow/DyadicPacking.lean
[depth]: ../../LGTLean/Examples/Z2Square/LinearDepth.lean
