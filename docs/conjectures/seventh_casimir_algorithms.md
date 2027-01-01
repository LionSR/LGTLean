# Calculating with the seventh Casimir

The [simplicity proof](seventh_casimir_proof.md) gives a way to work
directly on the chain of naive kets. No basis of all Fock monomials
or dense matrix of ket overlaps is needed. Here $d$ is the number of
kets in one nonempty sector of [arXiv:2407.19181v2](https://arxiv.org/abs/2407.19181v2),
Eq. (67). Use $N=d-1$ and, when $d\ge2$, $n=d-2$.

| Desired result | Method | Size in scalar arithmetic |
|---|---|---|
| Characteristic polynomial at one point | Integer gauge and four initial values | Linear in $d$, bounded working storage |
| State at a specified root | Propagate and solve a boundary system | Linear in $d$, final normal matrix of order at most four |
| Dual row at that root | Reflected transpose and unit pairing | Same order, no Gram inverse |
| Exact zero eigenvector | Two three-number recurrences | Linear in $d$, integer output |
| Squared fidelity at least $1-2^{-b}$ with that vector | Local integer tables | $O(\sqrt{db}+b)$ table entries for $b\ge1$ |

These counts concern a specified scalar evaluation, root or vector.
Finding roots and computing all polynomial coefficients have additional
cost. Large integer operations are more expensive than fixed precision
operations. There are separate bit bounds below.

## Run the verified algorithm

Build `LGTLean.Models.SU3Vertex.CompressedState` and put the following in
a Lean file. The example has all six labels equal to $d-1$.

```lean
import LGTLean.Models.SU3Vertex.CompressedState

open LGT.SU3Vertex.LoopChart.LoopChain

#eval equalLegs.fullArray 2 0
-- #[497280, 2795520, 497280]
#eval
  let r := equalLegs.compress 999998 0 20
  (r.center, r.work, r.array.first, r.array.values.size,
   (r.array.values.filter (· != 0)).size)
-- (500000, 22520, 496164, 7673, 4828)
```

`Q.fullArray N t` is exact, including dimension one. `Q.compress n t b`
takes a residual loop chain `Q`, excess $t$ and a positive number of bits
$b$. **The dimension parameters differ by one.** Both Lean arrays give
magnitudes. In the original ket order attach $(-1)^i$ at global index
$i$. Entries outside the returned window are zero. There is one arbitrary
overall scale. The exact three-entry example reduces to $(37,-208,37)$.
The Python interface below already attaches the signs.

[CompressedState.lean][exec] proves `fullArray_state` and `compress_spec`
for the actual array-producing functions. The latter gives a nonzero
vector $y$ in the sector and, for ground state $g$,

$$
 1-\frac{|\langle y,g\rangle|^2}{\|y\|^2\|g\|^2}\le 2^{-b}.
$$

This is the physical Fock inner product. Normalizing the vector is
unnecessary for the guarantee.

## Exact spectral calculation

Write $P(z)=\det(zI-H_2H_3 C_T)$ on the sector, in the notation of
the [proof](seventh_casimir_proof.md). Its roots are **scaled** energies.
Conjugate the two short matrices by the same diagonal with entries
$\prod_{j=1}^i\prod_k(x_k+j)$. Both new matrices are integral and have
second superdiagonal $-1$. Their product has fourth superdiagonal $1$.
Thus $P$ is $z$ times the characteristic polynomial of an integer
matrix of order $N$.

Take $h=\min(N,4)$ independent initial values. The first $N-h$ rows
of the eigenvalue equation determine the next entries without division.
Let $R(z)$ be the last $h$ equations of $zI-M$ evaluated on the resulting
columns. Then

$$
 P(z)=z(-1)^{N-h}\det R(z).
$$

[IntegerRecurrence.lean][rec] proves this identity over the integers,
over polynomials and after evaluation in **any commutative ring**.
In particular the modulus can be composite. `linear_cost` bounds products
with previous table entries by $32N$ and the required history by 32
scalars. Input bands, the small residual matrix and its determinant
are separate. The count refers to the dependencies of a streaming
implementation such as `sweep` in [the Python solver][py].

To recover **all** types of states by the same procedure, extend the
difference basis $e_j-e_{j+1}$ by $e_N$, where each $e_j$ is the signed
naive ket. The two bordered integer factors retain the outer pivot
([BorderFactors.lean][border]). The coordinate $0$ if $\sum x\le\sum y$,
otherwise $n$, is nonzero on every eigenvector in the new coordinates,
including the zero level ([UniversalEndpoint.lean][end]). Equivalently
the corresponding integer observation has nonsingular Krylov matrix,
and $P$ is separable over the rationals ([OneSeed.lean][seed]).

Propagate as before, using the full chain. Add one equation prescribing
that coordinate to be one. The resulting rectangular matrix $S$ has
$S^*S$ invertible at **every** complex argument. At a root the system
is consistent. [SpectralState.lean][state] constructs its unique solution
and proves that the decoded vector spans the physical eigenspace.
No claim of floating-point conditioning follows from invertibility.

[SpectralDual.lean][dual] uses the reflected transpose to obtain the row
pairing to one with the computed column. It evaluates the physical
projection coefficient, including the normalization by the squared norm.
[SpectralResolution.lean][resolution] proves the two matrices are mutual
inverses, and [SpectralTransitions.lean][transition] computes expectations
and paired transition amplitudes. The Python version can work directly in
$\mathbb Q[z]/(P)$, solving simultaneously at all roots and checking
both residuals and the pairing there.

## Seven constants for the exact ground state

Let $S(x)$ be the sum and $P_2(x)$ the second elementary symmetric
polynomial of the three residual counts. Their product is zero.
Put $A=S(x)+S(y)+3n+t+3$, $D=(A+1)(A+2t+6)$ and

$$
 F(u,v)=(A+1)\{A(S(v)+t+4)+P_2(u)-P_2(v)+t+3\}.
$$

The seven row constants are $S(x),P_2(x),S(y),P_2(y),D$,
$f=F(x,y+n)$ and $h=F(y+n,x)$. By [SymmetricRow.lean][sym] and
[RowConstants.lean][constants] the moving part of $F$ is affine.
Define

$$
\begin{aligned}
 X_i &= i(i(i+S(x))+P_2(x)),\\
 Y_i &= (N-i)((N-i)(N-i+S(y))+P_2(y)),\\
 p_i &= h+D i-Y_{i+1}+2 X_i, &
 q_i &= f-D i-X_i+2Y_{i+1}.
\end{aligned}
$$

A **single** annihilation suffices. In row $0\le i<N$ it gives the
equation on magnitudes $z$ with coefficients $(a,b,-c,-d')$ on
sites $i-1,i,i+1,i+2$,

$$
 (a,b,c,d')=(Y_i Y_{i-1},Y_i p_i,X_{i+1}q_i,X_{i+1}X_{i+2}).
$$

Set the absent outer coefficients to zero, including at each new
boundary when solving a subinterval. From $(1,0,0)$ run the update

$$
 (p,q,r)\longmapsto(bp+a q,\ cp-a r,\ d'p)
$$

from each end, reversing the row coefficients in the backward pass.
At cut $i$ combine the rows strictly before $i$ on the left and the
remaining rows on the right. Then $z_i=p_Lp_R-r_Lr_R$.
[FourTerms.lean][four] proves the kernel identity over rings.
[AlternatingKernel.lean][alt] proves strict positivity of the $z_i$
and the resulting alternating signs in the original basis.

## Local solves and the physical norm

The ratios rather than the entries are stable under clipping. Define

$$
 s_i=\frac{q_i X_{i+1}z_{i+1}}{p_i Y_i z_i},\qquad
 \alpha_i=\frac{X_i q_{i-1}}{p_i p_{i-1}},\qquad
 \beta_i=\frac{Y_{i+1}p_{i+1}}{q_i q_{i+1}} .
$$

Use zero for the missing interaction at either boundary. The row
equation becomes
$s_i=(1+\alpha_i/s_{i-1})/(1+\beta_i s_{i+1})$.
Both interactions are at most $1/16$. In the box where $s$ and $1/s$
are bounded by $16/15$, simultaneous iteration contracts errors in
these two variables by $31/240$. Iteration propagates changes one
edge per round. Consequently, solving only $k$ rows past an edge in
each direction (or to a true endpoint) gives the ratio at that edge
to log error at most $7^{-k-1}$ ([SegmentBounds.lean][segment]).

The same iteration preserves stronger neighboring inequalities.
[GroundTails.lean][tails] gives

$$
 z_{i+1}^2 \ge e^{2/(d+1)}z_i z_{i+2},\qquad
 \frac{\sum_{|i-m|>w}z_i}{\sum_i z_i}\le e^{-w(w+1)/(d+1)}
$$

for any maximizing $m$. The second estimate translates the two tails
towards the maximum by $w$ places. Their images are disjoint, avoiding
a dimension factor in the estimate.

Why can one use a sum of magnitudes for nonorthogonal kets?
The cubic operator has opposite signs on the two off-diagonals and
strictly decreasing diagonal. Propagating from opposite ends up to the
crossing of a given eigenvalue proves a common phase for that
eigenvector's overlaps with all signed kets. Its spectral resolution
therefore gives $\langle e_i,e_j\rangle>0$ ([GramSigns.lean][gram]).
Also $\langle e_i,g\rangle$ is constant because each difference lies
in the image of $D$. The resulting [positive expansion][positive] gives

$$
 \frac{\|\sum_i (u_i-1)z_i e_i\|^2}{\|g\|^2}
 \le \frac{\sum_i |u_i-1|^2 z_i}{\sum_i z_i}.
$$

The bound controls infidelity even for complex relative errors. No
estimate of a condition number is needed.

### Integer implementation

1. Bisect using solves padded by $\lceil\log_7 N\rceil$ on each side.
   Keep an extra site at each uncertain comparison. The search ends
   within one site of every maximum.
2. Put $w=\lceil\sqrt{7(d+1)(b+1)/10}\rceil$, $K=w+1$ and
   $k=\lceil\log_{49}(K^2 2^b)\rceil$. Keep the radius $K$ interval.
   Group edges in blocks of $k+1$. Solve each touched block once with
   $k$ rows of padding on each side. This shares work across edges.
3. In the direction of traversal multiply each estimated ratio by
   $1-7^{-k-1}$. Let $M$ be the maximum of 1 and the available
   discounted first ratios on the two sides. Start at $S/M$, where
   $S=8(K+1)(2K+1)2^b$. Round down at each site. Use the unrounded
   seed on the first step to either side. Every output is at most $S$.

[AccuracyPlan.lean][plan] uses an integer square root and integer
logarithms. The three contributions to the error bound are the tail,
$(2K7^{-k-1})^2$ from the local ratios, and $2(K+1)(2K+1)/S$
from rounding. Their sum is at most $2^{-b}$.
The output has at most $\min(d,2w+3)$ entries. `work` counts sizes of
all solved tables, including repeated sites in overlapping windows.
It is at most $10\sqrt N+6(K+k)$. It does not count machine instructions.

Each local table has at most $\max(2\lceil\log_7 N\rceil+2,3k+2)$
entries. With $B=4+t+3n+S(x)+S(y)$ (here $S(x)$ denotes the triple
sum), every row entry has absolute value at most $B^6$.
[BitBudget.lean][bits] bounds every returned magnitude from a solve
of $p$ rows by strictly less than $2^{2+p(1+6\lceil\log_2 B\rceil)}$.
The table integers can thus stay small even if a global continuant
has very many digits. The output bound $S$ is independent of the
residual counts.

## Why this support scaling is optimal

Fix $0<\varepsilon\le1/8$. Uniformly over sectors of dimension $d\ge2$,
the worst-case number of original kets needed for infidelity at most
$\varepsilon$ is

$$
 \Theta\!\big(\min(d,\sqrt{d\log(1/\varepsilon)})\big).
$$

For the lower bound take three equal legs $(N+t,N)$, $t^2\ge16N^3$.
The magnitudes are symmetric and their ratios to $\binom Ni^3$
are log-convex. At least half of $e^{-12r^2/N}$ of the total weight
is omitted by **any** $r$ sites with $4r\le N$.
To transfer this in the opposite direction, the commutation identity
for the cubic matrix and the Gram matrix bounds the off-diagonal
contribution to each row of the ground expansion by one quarter.
[GroundCondition.lean][condition] then gives a lower bound of half
the omitted fraction on the infidelity, even after optimizing arbitrary
complex amplitudes on the chosen sites. So
[OptimalSupport.lean][lower] gives $1-F\ge e^{-12r^2/N}/4$ for squared
fidelity $F$.

[Minimax.lean][minimax] and [SupportComparison.lean][comparison]
compare the upper and lower bounds directly. The binary window budget
is at most **19 times** any uniform support bound for $b\ge3$.
This statement concerns naive-ket support. It leaves room for better
constants, more economical bases, and smaller windows in special sectors.

## Reproducing the numerical checks

From `docs/conjectures/numerics`, with labels in order
$p_0,p_1,p_2,q_0,q_1,q_2$, run

```bash
python3 seventh_casimir_band.py 2 2 2 2 2 2 --zero --state 0
python3 seventh_casimir_band.py 2 2 2 2 2 2 --levels --check-states
python3 seventh_casimir_band.py 999999 999999 999999 999999 999999 999999 --bits 20
python3 seventh_casimir_check.py --max-label 6 --samples 150
python3 seventh_casimir_check.py --bench 1000 10000 100000 1000000 10000000
```

Use Python 3.10 or later. The dense comparison needs NumPy and
python-flint, and the symbolic solver and root isolation use python-flint.
Compression and the random sample check need only the standard library.
The Python code is independent of Lean. It provides a second implementation
for checking the formulas.

The dense sweep covered 1,522 sectors and 3,209 levels, including 139
with reversed sampling end. The exact characteristic polynomials,
right and left equations, normalization and zero modes agreed. Another
600 rounding checks used 150 chains of lengths up to 384, with residual
counts drawn at scales up to $10^{30}$.

Example measurements on equal labels with $t=0$, $b=20$ follow.
Times in milliseconds for Lean evaluation are medians of five runs
through $10^7$, then single runs. The two versions use the same
mathematical algorithm. The second precomputes the seven constants.
These measurements are machine-dependent and exclude import time.

| $d$ | Direct rows (ms) | Seven constants (ms) | Table entries | Largest solve | Output slots | Nonzero |
|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 106 | 16 | 803 | 23 | 247 | 142 |
| 10,000 | 340 | 54 | 2,410 | 23 | 771 | 462 |
| 100,000 | 1,037 | 181 | 7,270 | 26 | 2,429 | 1,496 |
| 1,000,000 | 3,171 | 559 | 22,520 | 26 | 7,673 | 4,828 |
| 10,000,000 | 12,476 | 1,894 | 70,814 | 29 | 24,253 | 15,570 |
| 100,000,000 | — | 8,484 | 223,002 | 29 | 76,685 | 50,158 |
| 1,000,000,000 | — | 32,606 | 706,136 | 32 | 242,491 | 161,458 |

At $d=10^9$ the first index is 499,878,755, the center is 500,000,000
and the largest output uses 58 bits. The Lean and Python arrays agreed
entry by entry after applying the sign convention. This comparison does
not require constructing the uncompressed billion-entry vector.

[exec]: ../../LGTLean/Models/SU3Vertex/CompressedState.lean
[rec]: ../../LGTLean/Models/SU3Vertex/IntegerRecurrence.lean
[py]: numerics/seventh_casimir_band.py
[border]: ../../LGTLean/Models/SU3Vertex/BorderFactors.lean
[end]: ../../LGTLean/Models/SU3Vertex/UniversalEndpoint.lean
[seed]: ../../LGTLean/Models/SU3Vertex/OneSeed.lean
[state]: ../../LGTLean/Models/SU3Vertex/SpectralState.lean
[dual]: ../../LGTLean/Models/SU3Vertex/SpectralDual.lean
[resolution]: ../../LGTLean/Models/SU3Vertex/SpectralResolution.lean
[transition]: ../../LGTLean/Models/SU3Vertex/SpectralTransitions.lean
[sym]: ../../LGTLean/Models/SU3Vertex/SymmetricRow.lean
[constants]: ../../LGTLean/Models/SU3Vertex/RowConstants.lean
[four]: ../../LGTLean/Net/Krylov/FourTerms.lean
[alt]: ../../LGTLean/Models/SU3Vertex/AlternatingKernel.lean
[segment]: ../../LGTLean/Net/Krylov/SegmentBounds.lean
[tails]: ../../LGTLean/Models/SU3Vertex/GroundTails.lean
[gram]: ../../LGTLean/Models/SU3Vertex/GramSigns.lean
[positive]: ../../LGTLean/Net/PositiveExpansion.lean
[plan]: ../../LGTLean/Models/SU3Vertex/AccuracyPlan.lean
[bits]: ../../LGTLean/Models/SU3Vertex/BitBudget.lean
[condition]: ../../LGTLean/Models/SU3Vertex/GroundCondition.lean
[lower]: ../../LGTLean/Models/SU3Vertex/OptimalSupport.lean
[minimax]: ../../LGTLean/Models/SU3Vertex/Minimax.lean
[comparison]: ../../LGTLean/Models/SU3Vertex/SupportComparison.lean
