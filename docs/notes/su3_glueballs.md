# Second-order SU(3) glueballs on the infinite lattice

In space dimension $D\ge2$, use the untruncated theory at fixed lattice
spacing with electric coefficient $a>0$ and real, constant plaquette
coupling $\beta$. For the Kogut–Susskind convention in
[the spectrum notes](../conjectures/particle_spectrum.md) one has
$a=g^2/2$ and $\beta=-1/(2g^2)$. Here $|\beta|/a$ must be sufficiently
small, depending on $D$.

## The mass and the moving bottom of the spectrum

For the generator in the gauge-invariant vacuum representation on
$\mathbb Z^D$, [`exists_mass_gap_three_second_order`][mass] proves
that the least positive spectral point is attained and equals

$$
 m=\frac{16a}{3}-|\beta|+c_D(\beta)\frac{\beta^2}{a}
       +O_D(|\beta|^3/a^2),
 \qquad
 c_D(\beta)=
 \begin{cases}
 \frac{13}{40}-\frac{11}{306}(8D-12)&\beta\le0,\\
 \frac14-\frac{11}{612}(8D-12)-\frac{5}{306}&\beta>0.
 \end{cases}
$$

For the conventional magnetic sign $-x$, $x\ge 0$, the identity
[`signedMassThree_neg`][threshold] recovers the
[negative-coupling polynomial](../../LGTLean/Models/YangMills/MassCoefficientThree.lean)
from the [torus proof](../../LGTLean/Examples/GlueballMinimumThree.lean).
At positive coupling the odd branch supplies the second-order mass.
The statement about the location of the exact minimum below uses $\beta<0$.

The Lean theorem allows $|\beta|\le\theta\le x_0a$ with remainder
$K\theta^3/a^2$. At zero coupling use the electric spectrum.
The [coefficients][threshold] include the following special cases.

| $D$ | Negative $\beta$ | Positive $\beta$ |
|---:|---:|---:|
| 2 | $1109/6120$ | $11/68$ |
| 3 | $-217/2040$ | $11/612$ |

For **negative** $\beta$, [`exists_glueball_quadratic_three`][edge] supplies
the infinite-volume matrix and a continuous periodic least energy $E(k)$.
Put $r=\sum_i(2-2\cos k_i)$, $s=2-2/D$, $w=11\beta^2/(612a)$
and $\eta=K_D|\beta|/a\le1/32$. Then $m=E(0)$ **exactly** and

$$
 (1-\eta)w s r \le E(k)-m
 \le (1+\eta)w \min(2r,sr+r^2/(2D)).
$$

Thus there is a strict minimum modulo periods. A sharper upper bound
uses $sr+2\sum_i(d_i-r/D)^2/(4D-r)$, $d_i=2-2\cos k_i$, with the
correction zero at the corner and for $D=2$. In particular the
correction vanishes when all cosines are equal.

The bottom is simple and real analytic in a neighborhood of each
$k$ with $r\le D/2$. It has a direction-independent quadratic term,

$$
 E(k)=m+b\sum_i k_i^2+O(\|k\|^4),\qquad
 b>0,\quad |b-ws|\le\eta w s.
$$

Here `.mass` concerns the full generator. Simplicity and multiplicities
are statements about the finite Bloch matrix. Identifying the full
spectral multiplicity of the infinite-volume generator would require
a further argument.

## Two ways to reduce the matrix size

**Through order two.** Put $x=\beta^2/a$, $\rho=11/612$, $w=\rho x$ and
$\gamma=5/1224$. The $D(D-1)$ oriented plaquette modes separate
into two blocks of size $p=\binom D2$. With unsigned and oriented
link incidence waves $B,C$ the model matrices are

$$
 e I-\rho x B B^*, \qquad o I+\gamma x C C^*,
$$

where

$$
\begin{aligned}
 e&=16a/3+\beta+x(13/40-\rho(8D-16)),\\
 o&=16a/3-\beta+x(1/4-\rho(8D-12)-4\gamma).
\end{aligned}
$$

The [finite torus calculation](../../LGTLean/Models/YangMills/SquareIncidenceWaves.lean)
works for every side $L\ge 2$ and arbitrary real coefficients $x_0,y_0$ in
$x_0 I+y_0 A^* A$. Here $A$ is the [link by square matrix](../../LGTLean/Models/YangMills/SquareIncidence.lean).
Its signed entries count backward traversals positively, reversing the
sign of $C$. This sign cancels in the Gram matrix. Period two is included
because the calculation counts **each** shared link. The
[characteristic polynomials](../../LGTLean/Gauge/Lattices/PairWaveSpectrum.lean)
retain the multiplicities even when the two odd energies coincide.
The side restrictions of the physical model still apply.

The [parity decomposition](../../LGTLean/Models/YangMills/GlueballParityThree.lean)
takes the [same matrix as in the torus calculation](../../LGTLean/Examples/GlueballBandThree.lean)
to [these two blocks][fourier]. [The infinite-volume theorem][infinite]
takes the spectral matching to the limit.
At each real momentum the eigenvalues of the true matrix admit a matching
including multiplicities within the uniform cubic error. A momentum
independent error alone would not locate the minimum on a continuous torus.

For $D\ge3$ the second-order eigenvalues are

* $o$ with $p-(D-1)$ slots, and $o+\gamma x r$ with $D-1$,
* $e$ with $p-D$ slots, and the $D$ roots of one secular polynomial.

At coincident values the multiplicities add. For $D=2$ the two levels
are $e-\rho x(8-r)$ and $o+\gamma x r$.
The [two-pass formula][secular] evaluates the entire characteristic
polynomial at a scalar in **linear work in $D$**. Sum $r$ and put
$c_i=2+2\cos k_i$, $h_i=e-w(4D-r-2c_i)$, $u_i=-w c_i$.
From $P=1,Q=0$ update both together by

$$
 (P,Q)\mapsto((z-h_i)P,(z-h_i)Q+u_i P).
$$

The degree-$D$ factor is $P-Q$. There is no division by $z-h_i$, so
repeated directions and points at the poles cause no exceptions.
[GlueballModesThree.lean][modes] transfers this labeling to the physical
band within the cubic error.

**For the exact matrix at $\beta<0$.** If $m'$ distinct cosines occur in $k$, the
number of distinct levels is at most $\min(D(D-1),9(m')^2)$.
[GlueballCosinesThree.lean][cosines] folds each coordinate into
$[0,\pi]$ and uses a Hermitian representative with the same characteristic
polynomial. Permutations of equal coordinates act on the ordered pairs.
The usual quotient on orbits can miss eigenvalues. To avoid this,
[PairCompression.lean][compression] marks up to two directions per
color so a representative of every original orbit is a singleton
of the smaller symmetry group's partition. Each quotient entry is
assembled from at most seven types of samples ([PairAssembly.lean][assembly]).
Normalize by the square roots of the cell sizes. The spectrum is
preserved, and [OrbitEigenvectors.lean][weights] recovers multiplicities
from sums of squared eigenvector entries on the marked singletons
weighted by original orbit sizes. This requires access to entries of
the representative. It is not a formula for the unknown exact entries.

## Exact diagonal branches

For $\beta<0$ one can track five analytic, even, periodic energy labels
along $k=(t,\ldots,t)$. This also describes momenta whose coordinate
cosines all agree. Omit any label of zero multiplicity. The table gives
the multiplicities of the factors and the leading derivative coefficients $s_j$.
When labels coincide, add their multiplicities.

| Label | Multiplicity | $s_j$ |
|---|---:|---:|
| Even uniform | $1$ | $4(D-1)$ |
| Even standard | $\min(D,p)-1$ | $2(D-2)$ |
| Even residual | $\max(p-D,0)$ | $0$ |
| Odd standard | $D-1$ | $5D/11$ |
| Odd residual | $p-D+1$ | $0$ |

[GlueballDiagonalThree.lean][diagonal] factors the exact characteristic
polynomial with these labels. [GlueballVelocitiesThree.lean][velocity] gives

$$
 |F'_j(t)-s_j w\sin t|\le 4\eta D w|\sin t|.
$$

The three labels with positive slope coefficient are strictly increasing
on $[0,\pi]$ when present. Vanishing of a leading coefficient does not
imply an exactly flat branch. The [uniform even branch][bottom] is
the exact bottom. Every other active label is higher by at least
$D w(1+\cos t)$. At $\pi$ all even levels coincide and the bottom has
multiplicity exactly $\binom D2$. At rest all odd levels coincide.

## Why the small-momentum error remains small

The exact infinite-volume matrix has a Hermitian analytic representative
on real momenta. The exponentially decaying hopping remainder can be
compared after subtracting the respective constant modes at rest.
[RelativeBloch.lean][relative] expresses this error as a weighted sum
of squared differences $|v_i-e^{ik\cdot z}v_j|^2$. Summing over nested
cubes retains the exact second moment $R(R+1)/3$ of a coordinate in
a radius-$R$ cube. This controls the error by a multiple of the
second-order excess quadratic form, even when the excess vanishes.

The model comparison uses the sharp factor $2-2/D$ for a pair incidence
matrix ([PairNorm.lean][pair]). The same argument gives a
[torus comparison][lattice] with coefficient $D/4$ in the character
estimate. The [comparison for complete internal couplings](../../LGTLean/Gauge/Lattices/HypercubicInternalSpectrum.lean)
has the same bound for any finite number of internal labels.
[RelativeMatching.lean][matching] uses the absolute and
relative form estimates for the same eigenvalue labeling. An analytic
implicit function at a simple root and hypercubic symmetry give the
isotropic quadratic expansion.

## The cost of comparing plaquette forms

Let $C$ be the infimum of the constants in
[the character comparison](../../LGTLean/Gauge/Lattices/HypercubicComparisonRate.lean).
The numerator is the phase cost $\sum_\mu(1-\cos k_\mu)\sum_i|v_i|^2$
plus $V(v)=\sum_{i,j}|v_i-v_j|^2$. The denominator is the nearest-plaquette
form $Q$, with every internal label coupled to every label across a common
link and also on the same face. Take $D\ge 3$, a torus of side $L\ge 3$
and any nonempty finite label set $R$. Then

$$
 \frac{(D-1)(D-2)}{2(2D-3)} \le C \le \frac D4,
 \qquad \lim_{D\to\infty}\frac{C}{D}=\frac14.
$$

The limit allows $L$ and $R$ to change with $D$. No convergence of the
other factors in a mass estimate follows from this limit.

For the upper bound, sum the field on each fibre. Its scalar form plus
$(8D-11)$ times the sum of the variations within individual fibres is
exactly $Q$ (`internalNeighbourForm_eq`). In the reverse direction, lifting a
scalar field by sharing the amplitude equally among the labels preserves
both $V$ and $Q$. At zero momentum the best constant is exactly $(D-1)/8$.
A difference of vertex indicators lifted through the unsigned incidence
matrix attains it (`internalNeighbourForm_one_optimal`).

For the stronger lower bound above, choose a character with nontrivial
phase $z$ in just one direction. Assign amplitude $z$ to the planes through
that direction and $1$ to all others. After the lift, with $d=|1-z|^2$,

$$
 V=(D-1)^2(D-2)d,\qquad Q=2(D-1)(2D-3)d.
$$

Taking only the variation term in the numerator already gives the claimed
lower bound. This leaves an additive gap of less than $1/2$ for every $D$.
The bounds leave the exact finite-dimension constant for all momenta undetermined.

### Two orientations and the short torus

The [oriented comparison](../../LGTLean/Examples/GlueballRestOriented.lean)
enters [the lower dispersion coefficient and the smallness estimate](../../LGTLean/Examples/GlueballRestComparison.lean)
for **every** $N\ge 3$. It costs $\max(1,D/4)$, the same constant as in the
single-orientation estimate. In $D=3$ the old two-orientation constant was
$8170$ and the new one is $1$. These changes concern a factor in the bounds.
The other constants, including the tail sum, still depend on dimension.

For $L=2$, parallel plaquettes can share two links. Let $\delta$ be the
[incidence deficit](../../LGTLean/Gauge/Lattices/PairWaves.lean)
of a scalar field. The energy counted with link multiplicities is
$2\delta$. Cauchy–Schwarz on the $D-1$ entries in each adjoint incidence
row [bounds the overcount](../../LGTLean/Gauge/Lattices/HypercubicParallelPlanes.lean)
by $\delta/(D-1)$. Each square also contributes to the internal variation
with coefficient [at least $4D-5$](../../LGTLean/Gauge/Lattices/HypercubicFibreDegree.lean).
For at least two labels, the fibre-sum field pays at most half the scalar
phase cost. This absorbs the loss and gives the
[same rounded bound](../../LGTLean/Gauge/Lattices/HypercubicFibreComparison.lean)
for all $L\ge 2$. The physical rest estimates use $L\ge 5$.

## A scalar heat kernel and a check of the formulas

Define

$$
 H_t(y)=(2\pi)^{-D}\int_{[-\pi,\pi]^D}
  e^{-t(E(k)-m)} e^{i k\cdot y}\,dk .
$$

[GlueballHeatThree.lean][heat] proves, uniformly in $y$,

$$
 \left|(4\pi b t)^{D/2} H_t(y)-e^{-|y|^2/(4bt)}\right|\le K/t .
$$

Replacing $bt$ in the comparison by $u=wst$ gives the explicit error
$(6\eta+150/u)6^{D/2}$. This describes the lowest scalar dispersion.
It does not assert a limit for a particular interacting field correlation
function or a continuum mass gap.

For $F=\binom D2 L^D$ faces, the matrix has $2F$ rows. Each row has
at most $2(8D-11)$ nonzero entries for $L\ge3$. Even that extra factor
of $D$ can be avoided. The [two-pass identity](../../LGTLean/Models/YangMills/IncidenceThree.lean)
uses a link record of one real weight and two complex amplitudes.
Each face contributes to four records, then reads four records and
subtracts its own contribution. The product equals
`glueballMatrixThree a β *ᵥ v` for arbitrary complex face coefficients.
With indexed incidence lists this takes $4F$ updates, $4F$ reads and
constant work per output. This statement counts the incidences. It
does not bound the cost of evaluating an unevaluated Lean `Finset.sum`
or the precision required by a numerical eigensolver.

[su3_glueball.py][py] implements this calculation in NumPy with storage
linear in the number of faces and links. To run both checks with timings,

```bash
python3 docs/conjectures/numerics/su3_glueball.py --bench
python3 docs/conjectures/numerics/su3_glueball_modes.py --bench
```

The dense reference expands all intermediate channels independently.
On the four included small cases the largest absolute discrepancy in
a double-precision matrix-vector product was below $10^{-12}$.
On a $48^3$ torus (331,776 faces) the product uses 1,327,104
incidences per pass. Storing the dense complex128 matrix would require
about 6.4 TiB.
[The spectral test](../conjectures/numerics/su3_glueball_modes.py)
also compares the weighted quotient to ten generic random invariant
Hermitian matrices and 40 second-order Bloch matrices, checks the
secular formula at real and complex points, and matches plane waves
to the position-space calculation on three tori. For two colors
of equal size with at least four axes each, the marked quotient
has order 32. The examples at $D=50,1000,10^6$ check the sum of the
spectral weights after diagonalization. Large-$D$ timings illustrate
the algebraic scaling, with no claim that the chosen sample coupling
lies in the physical strong-coupling window for such dimensions.

These calculations test the finite formulas. The infinite-volume and remainder
claims rely on Lean proofs. No priority is claimed for the coefficients
of a strong-coupling series. See the [literature discussion][literature].

[mass]: ../../LGTLean/Examples/GlueballSignedMass.lean
[threshold]: ../../LGTLean/Models/YangMills/ThresholdThree.lean
[edge]: ../../LGTLean/Examples/GlueballQuadraticThree.lean
[fourier]: ../../LGTLean/Models/YangMills/FourierThree.lean
[infinite]: ../../LGTLean/Examples/GlueballInfiniteThree.lean
[secular]: ../../LGTLean/Models/YangMills/SecularThree.lean
[modes]: ../../LGTLean/Examples/GlueballModesThree.lean
[cosines]: ../../LGTLean/Examples/GlueballCosinesThree.lean
[compression]: ../../LGTLean/Net/PairCompression.lean
[assembly]: ../../LGTLean/Net/PairAssembly.lean
[weights]: ../../LGTLean/Net/OrbitEigenvectors.lean
[diagonal]: ../../LGTLean/Examples/GlueballDiagonalThree.lean
[velocity]: ../../LGTLean/Examples/GlueballVelocitiesThree.lean
[bottom]: ../../LGTLean/Examples/GlueballDiagonalEdge.lean
[relative]: ../../LGTLean/Reduction/RelativeBloch.lean
[pair]: ../../LGTLean/Net/PairNorm.lean
[lattice]: ../../LGTLean/Gauge/Lattices/HypercubicNeighbourSpectrum.lean
[matching]: ../../LGTLean/Reduction/RelativeMatching.lean
[heat]: ../../LGTLean/Examples/GlueballHeatThree.lean
[py]: ../conjectures/numerics/su3_glueball.py
[literature]: ../conjectures/particle_spectrum.md
