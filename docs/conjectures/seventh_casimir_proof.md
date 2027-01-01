# Why the seventh Casimir separates the trivalent SU(3) states

For the operator of [arXiv:2407.19181v2](https://arxiv.org/abs/2407.19181v2),
Eq. (67), the conjecture immediately before Eq. (76) holds in arbitrary
dimension. The main theorem in [SeventhSpectrum.lean][spec] is

```lean
theorem finrank_sector_inf_seventh_eigenspace_le_one
    (w : Bool × Fin 3 → ℕ) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 1
```

The proof yields a stronger computational fact. **One coordinate, selected
from the counts alone, is nonzero on every nonzero eigenvector** in the
coordinates below. This permits one normalization for all roots, including
zero after adjoining the final ket. See [the algorithms](seventh_casimir_algorithms.md).

This note is a guide to the proofs in [SU3Vertex][su] and [InversePositive][ip].
The latter directory contains a criterion for nonsymmetric band matrices
independent of gauge theory. In particular the argument does not need the
[stronger theorem on minors](seventh_casimir.md#a-stronger-statement-that-implies-the-claim).

## 1. Factor before estimating

Exchange the species if necessary to put the excess determinant power
on the first species, and write it as $t\ge 0$. The cases of zero or
one ket are immediate. For $d=n+2$ kets the residual counts are triples
$x,y$ of nonnegative integers each with minimum zero. Add $j$ clockwise
and $n+1-j$ counterclockwise circuits to get ket $j$. Use alternating
signs $e_j=(-1)^j\,\mathrm{ket}_j$.

Multiplication by the two determinants, followed by harmonic projection,
takes the signed kets of the shorter chain to $e_j-e_{j+1}$. This
injective map $D$ has image of codimension one. Its orthogonal complement
is the zero eigenspace, by the [kernel theorem][ker]. The positive
spectrum of $DD^*$ comes from $D^*D$ on the shorter chain. Here $^*$
is the physical adjoint, which cannot be replaced by a coordinate transpose.

In column $j$ on the shorter chain write $X=x+j$, $Y=y+n-j$, adding
scalars to all three components. Define

$$
H_a=\prod_i\left(t+a+\sum_{k\ne i}(X_k+Y_k)\right).
$$

Each $H_a$ is independent of $j$. In signed coordinates the exact
intertwining identity is

$$
 D AB=H_2H_3\,C_T D.
$$

$A$ and $B$ are integer, five-diagonal, and generally nonsymmetric.
The two factors arise by applying the two triple annihilations separately,
with denominators $H_2,H_3$. [FactorSpectrum.lean][fac] proves the
characteristic polynomial identity, with the extra factor of the variable
for the zero mode. The factorization preserves the original Fock inner
product throughout the transfer.

The reduction in [LoopChart.lean][chart] evaluates the matrix of first
species variables at the identity and uses the nine pair variables for
the other matrix. On the harmonic subspace the six off-diagonal variables
suffice. The three harmonic equations give a triangular reconstruction
of the required first, second and third transverse derivatives
([NormalDerivatives.lean][normal]). The passive descent is a determinant
of derivatives in the pairs. [CapelliShift.lean][cap] pulls an arbitrary
power of a determinant through the active descent. This leaves formulas
of fixed size even when the leg labels grow. See [CasimirFactors.lean][coef]
and [LoopMatrix.lean][mat] for the actual entries.

## 2. Two observations by energy

Let $v_j=\prod_i(x_i+j)$. Write $p_j,q_j$ for the two positive
nearest-neighbor rates to the left. In column $j$ the two entries
above the diagonal of $A$, when present, are

$$
 A_{j-1,j}=-v_j p_j,\qquad A_{j-2,j}=-v_j v_{j-1}.
$$

Use $q$ in place of $p$ for $B$. The other two entries follow by
reversal. Both matrices have positive diagonal, nonpositive off-diagonal
entries and nonnegative signed column sums.

Write $T=H_3/2$ and $Z=3+\sum_i(X_i+Y_i)$. Bounds on **absolute**
column sums give

$$
 \|A\|_1\le T^2\frac{Z+4t}{Z+t},\qquad
 \|B\|_1\le T^2\frac{Z+t}{Z+4t}.
$$

The two ratios cancel. For a positive eigenvalue $\sigma^2$ of $AB$
we get $0<\sigma\le T^2$ ([ProductBound.lean][pb]).
Turn the equation into a coupled pair

$$
 A u+\sigma z=0,\qquad B z+\sigma u=0.
$$

The second vector $z$ is the eigenvector. It suffices to work over the
reals and then apply the conclusion to real and imaginary parts.

Set $w_0=1$, $w_{j+1}=T w_j/v_{j+1}$. Conjugate each factor by
$M_{ij}\mapsto w_i^{-1}M_{ij}w_j$ and delete its last row and first
column. For each shifted matrix $K$ the following strict inequality is
proved in [WeightedEnergy.lean][we].

$$
 2(T^2+K_{ii})+\sum_{j\ne i}|K_{ij}+K_{ji}|<0.
$$

It is essential to add the entries **inside** the absolute value.
The second superdiagonal was scaled to $-T^2$ and cancels part of
the former diagonal. Consequently $h^TKh<-T^2\|h\|_2^2$ for $h\ne0$.
If $u_0=z_0=0$ the two shifted estimates force $u=z=0$. This already
gives multiplicity at most two.

For a prefix ending at $k$ impose the equations in rows $0,\ldots,k-1$
and set all values after $k$ to zero. The same argument gives a unique
solution for arbitrary initial data, continuous in the coupling throughout
$[0,\sigma]$. More quantitatively, compare two solutions of those rows
with the same initial values, allowing a discrepancy at $k+1$. Write
$h_j$ for the sum of the absolute discrepancies at $j$. Then

$$
 T h_k\le \tfrac52 v_{k+1} h_{k+1}.
$$

The only external forcing is from the second superdiagonal in row $k-1$.
In the energy estimate the shifted cross terms cost at most the squared
norm minus half the last squared component. [Transmission.lean][trans]
uses this boundary term to obtain the displayed estimate.

## 3. From two observations to one

Reverse if necessary so $\sum x_i\le\sum y_i$. We show that $z_0=0$
is impossible. By the preceding argument we may rescale to $u_0=1$.
The main issue is that a recurrence with a second superdiagonal can
change sign by jumping over a site.

Use a cut $k$ with the following properties, or take $k=n$ if there
is none. Take the **first** such cut. Require $2\le k<n$ and
$v_k,v_{k+1}\le 2T/15$. In either matrix the absolute column sums
restricted to rows at or beyond $k$ must be at most $C=9\sigma/20$
for columns $j\ge k$, and at most $C/2$ for $j=k-1,k-2$.
Earlier columns cannot reach the cut.

Start the prefix with $u_0=1$, $z_0=b$ for $0<b\le1$.
At zero coupling both sections are positive by the column sign conditions.
Continue in the coupling. The two key local facts, explained below, are

* a first zero at site 1 is impossible,
* a first interior zero at $i+1$ would make $i+1$ a valid cut.

The last site cannot vanish by the column sign argument
(`Section.positive_end`). Minimality of the cut excludes all remaining
sites. By continuity as $b\downarrow0$ the section for $(1,0)$ is
nonnegative. See [EndpointSection.lean][es] and [ShootingCriterion.lean][crit].

If the cut is the last site, uniqueness and the column signs now
contradict the full equations. Otherwise compare the putative full
solution to the section. With $m=\sum_{j>k}h_j$ the transmission
estimate gives $h_k\le m/3$, $h_{k-1},h_{k-2}\le m/9$.
Summing the equations at and beyond the cut and using the nonzero
nonnegative section gives the strict balance inequality

$$
 (\sigma-C)m < (\sigma+C)h_k + (C/2)(h_{k-1}+h_{k-2}).
$$

The right side is at most $8\sigma m/15$, while the left is
$11\sigma m/20$. This contradiction is [TailBudget.lean][tb].
Finally [SingleObservation.lean][one] makes the reversal explicit.
When $\sum x_i>\sum y_i$ sample the **last** coordinate of the
shorter chain. The conclusion holds for all levels simultaneously.

## 4. The local test for a jump

At a first zero $u_{i+1}=0$ during continuation let $\tau\in(0,\sigma]$
be the current coupling, $r=\tau^2$. If the zero occurs in the other
component interchange the factors. At $i=0$ with initial data $(a,b)$
the first two rows would imply

$$
 p_2 q_1(A_{00}a+\tau b)\le \tau(B_{00}b+\tau a).
$$

But $p_2q_1>B_{00}+\sigma$ and either $a\le b$ or
$p_2q_1 A_{00}\ge\sigma^2$ ([EndpointChecks.lean][ec]). The latter
test uses the product of separate column bounds for the factors.

For an interior jump, $1\le i\le n-2$, set

$$
\begin{aligned}
 P&=p_{i+2}, & Q&=q_{i+1}, & K&=p_i, & R&=q_i+v_{i-1},\\
 d&=A_{ii}, & D&=B_{ii}, & E&=A_{i-1,i-1}, &
 \beta&=B_{i-1,i-1}-\sum_{j<i-1}|B_{j,i-1}|.
\end{aligned}
$$

Use $a=v_i$, $b=v_{i-1}$ locally. The five numbers
$x=a u_i$, $y=a\tau z_i$, $w=a v_{i+1}\tau z_{i+1}$,
$f=\tau z_{i-1}$ and $l=u_{i-1}$ obey

$$
\begin{aligned}
 P(y+(d-a(K+b))x+a f)&\le w, & Q w&\le Dy+r x,\\
 Kx&\le E l+f, & f&\le (K+b)x, & r l+\beta f&\le Ry+w .
\end{aligned}
$$

These inequalities use both individual rows and sums over prefixes,
see [Contact.lean][contact]. They turn information about all the
preceding sites into two scalar tests [FirstZero.lean][first].

1. The inequalities $P\le K$ and $(P+R)E<K(PQ-D)$ imply
   $L=d(PQ-Qb-E)<r$. Indeed $(KQ-E)w\le(KD+ER)y+r f$.
   Insert the lower bound for $w$ and use $f\le(K+b)x$.
2. When the jumping component belongs to the passive factor, put
   $\alpha=3P/8$. Then $\alpha(P+R)\le PQ-D$, $2E\le\alpha K$
   and a second lower bound is available,
   $U=\alpha K\beta+(D+\alpha R)(d-a(b+K/2))\le r$.

Let $W$ be the product of the global column bounds, $F$ a common
upper bound on the absolute column sums from $i$ onward, and
$S=\sum x_j+\sum y_j$ for the original residual counts.
The formulas for $W,F$ in [TailEnvelope.lean][env] only use endpoint
columns, with corrections for overlaps when the two sorted triples
have different spacings. In particular $r\le\sigma^2\le W$.
The decisive inequalities are

$$
\begin{aligned}
 (10n+t)(L-W)+S(L-5F^2)&\ge0 &&\text{(active)},\\
 (22n+32t)(L-W)+30t(U-W)+S(L+U-10F^2)&\ge0 &&\text{(passive)}.
\end{aligned}
$$

If $5F^2\ge r$, every term on the corresponding left side is
nonpositive and the first is negative. Thus $5F^2<r$, so
$F\le9\sigma/20$. The volume and edge bounds now give all the cut
conditions at $i+1$. The application is [LoopShooting.lean][stop].
Proving that a jump can only occur beyond a suitable cut avoids a
global assertion of positivity at every coupling.

## 5. How the finite checks cover unbounded labels

Sorting the two triples independently preserves the numerator matrices.
For sorted gaps $(A,B)$ and $(C,D)$ the chosen orientation says
$2A+B\le2C+D$. [ShootingChambers.lean][chambers] parameterizes
this cone by three maps from a nonnegative orthant. The other variables
are $i-1$, $n-i-2$ and $t$. All seven parameters are unbounded.
The checks in [ContactChecks.lean][checks] prove the two inequalities
in each chamber by coefficient comparison. The inequalities describing
the suffix itself have an extra displacement variable.

[PolynomialCertificate][pc] reduces the comparisons to natural number
arithmetic in the Lean kernel. A monomial with exponent vector $e$
occupies position $w\cdot e$ in a large radix. The proof checks injectivity
on a total degree simplex, coefficient sizes, absence of carries and the
implication from a comparison of packed digits to the real inequality.
[ShootingGrid.lean][grid] uses

    w = (292598, 291656, 260172, 256417, 206, 512, 4959)

for degree 13. This requires 3,803,775 positions versus $14^7=105,413,504$
in the rectangular grid. The degree-six inputs can be folded modulo
31,961 positions and then unpacked into the final grid before multiplication.
The choice of weights and multipliers is heuristic. Their validity is
proved by the kernel. No floating-point or computer algebra output
is trusted in the theorem.

A separate result illustrates the additional structure of the low
levels. [ModeSampling.lean][samples] uses successive differences of
ratios of eigenvectors to prove that **any three** increasing sample
sites on the shorter chain determine a vector in the span of the first
three positive levels. It gives the reconstruction map and the positive
sign of the corresponding three-by-three determinants.

[spec]: ../../LGTLean/Models/SU3Vertex/SeventhSpectrum.lean
[su]: ../../LGTLean/Models/SU3Vertex/
[ip]: ../../LGTLean/Net/InversePositive/
[ker]: ../../LGTLean/Models/SU3Vertex/SeventhCasimir.lean
[fac]: ../../LGTLean/Models/SU3Vertex/FactorSpectrum.lean
[chart]: ../../LGTLean/Models/SU3Vertex/LoopChart.lean
[normal]: ../../LGTLean/Models/SU3Vertex/NormalDerivatives.lean
[cap]: ../../LGTLean/Models/SU3Vertex/CapelliShift.lean
[coef]: ../../LGTLean/Models/SU3Vertex/CasimirFactors.lean
[mat]: ../../LGTLean/Models/SU3Vertex/LoopMatrix.lean
[pb]: ../../LGTLean/Models/SU3Vertex/ProductBound.lean
[we]: ../../LGTLean/Models/SU3Vertex/WeightedEnergy.lean
[trans]: ../../LGTLean/Net/InversePositive/Transmission.lean
[es]: ../../LGTLean/Net/InversePositive/EndpointSection.lean
[crit]: ../../LGTLean/Net/InversePositive/ShootingCriterion.lean
[tb]: ../../LGTLean/Net/InversePositive/TailBudget.lean
[one]: ../../LGTLean/Models/SU3Vertex/SingleObservation.lean
[ec]: ../../LGTLean/Models/SU3Vertex/EndpointChecks.lean
[contact]: ../../LGTLean/Net/InversePositive/Contact.lean
[first]: ../../LGTLean/Net/InversePositive/FirstZero.lean
[env]: ../../LGTLean/Models/SU3Vertex/TailEnvelope.lean
[stop]: ../../LGTLean/Models/SU3Vertex/LoopShooting.lean
[chambers]: ../../LGTLean/Models/SU3Vertex/ShootingChambers.lean
[checks]: ../../LGTLean/Models/SU3Vertex/ContactChecks.lean
[pc]: ../../LGTLean/Net/PolynomialCertificate/
[grid]: ../../LGTLean/Models/SU3Vertex/ShootingGrid.lean
[samples]: ../../LGTLean/Models/SU3Vertex/ModeSampling.lean
