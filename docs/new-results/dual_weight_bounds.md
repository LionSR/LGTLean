# How severe are the signs in the Wilson trace expansion?

At fixed rank and positive coupling, **the average sign is exponentially small in
the lattice volume** for both $SU(N)$ and $U(N)$ after summing all link labels
in $d\ge4$, and with the labels retained already in $d\ge3$. The same 30-copy
configuration works for every rank after contraction. In three dimensions one small example
explains why keeping a representation label can be expensive. Five cubes carry a
strictly positive weight. Resolving just one link gives two terms of opposite signs,
with average sign exactly $1/N$. More generally we can sum the labels on **any
outward cubical boundary in three dimensions** by a positive tensor network with
one bit per singular link. Its weight obeys sharp bounds in the boundary area.

## What is being sampled?

Use the periodic hypercubic lattice of extent $L$, volume $V=L^d$, with
$P=\binom d2 V$ plaquettes, normalized product Haar measure, unnormalized traces,
$N\ge2$ and $t=\beta/(2N)$. Write $m=(n,\bar n)$ and $F=\sum_p(n_p+\bar n_p)$.
Our convention is

$$
 Z=\int \exp\left(2t\sum_p\operatorname{Re}\operatorname{tr} U_p\right)dU
   =\sum_m T_m W_m,\qquad
 T_m=\prod_p\frac{t^{n_p+\bar n_p}}{n_p!\bar n_p!},\qquad
 W_m=\int\prod_p(\operatorname{tr}U_p)^{n_p}
                   (\overline{\operatorname{tr}U_p})^{\bar n_p}dU .
$$

This is equation `Yang_exp` of [Gagliardi and Unger](https://arxiv.org/abs/1811.02817).
The [earlier note](../conjectures/dual_yang_mills_weights.md) gives the precise
positivity claims, including [arXiv:1911.08389](https://arxiv.org/abs/1911.08389),
TeX line 647. There are two different questions.

* **After contraction**, the sampling weights are $T_m W_m$.
* **With labels**, insert a central symmetric-group projector on the forward
  strands at each link. The sampling weights are $T_m W_{m,\lambda}$.
  The sum over labels is $T_m W_m$. The identification of this projector
  convention with the displayed basis sum in `final_form` remains a
  [paper argument](../paper-gaps/dual_weights_resolved_terms.tex).

All these weights are real. For $SU(N)$ this follows by conjugating the link
matrices and using the reality of the central coefficients. For $U(N)$ independent
scalar link phases kill every unbalanced occupation. On balanced occupations the
weights agree with $SU(N)$, separately for each label. In particular the same
cancellation at the five cubes occurs for both groups.

For either choice let $Z_{\rm abs}$ sum the absolute sampling weights and let
$\sigma=Z/Z_{\rm abs}$. For $\beta>0$ and every $L\ge3$, define

$$
 c(K,a)=K^{-2}\log\!\left(1+2a e^{-4dK\beta}\right).
$$

| Weights | Range | $K$ | $a$ | Bounds |
|---|---|---|---|---|
| Contracted, $SU(N)$ and $U(N)$ | $d\ge4$ | 53 | $t^{30} N^{-26}/(N^2-1)$ | $e^{-\beta P}\le\sigma\le e^{-c(K,a)V}$ |
| With labels, $SU(N)$ and $U(N)$ | $d\ge3$ | 43 | $t^{22}\binom N2 N^{-21}$ | $e^{-2\beta P}\le\sigma\le e^{-c(K,a)V}$ |

Thus $-\log\sigma$ is of order $V$. The upper rate is strictly positive even
at small fixed $\beta$, although it can be very small. The estimates give
neither the limiting rate nor optimal dependence on $\beta$ or $N$. They concern
these specific expansions. The original Wilson integrand is positive, and
regrouping can change the sign problem.

## A local sign test gives the volume law

A single negative coefficient need not carry an appreciable fraction of the
total weight. The key is to **sum over an arbitrary exterior exactly**.
Take an occupation of at most $K$ occupied links with signed contribution
$-a$, including $T_m$. For the version with labels it suffices to specify the
label at the contact below and sum all others. Choose a maximal packing of
translates with disjoint link sets. Each translate excludes at most $K^2$
translations, one per possible collision of two links. This gives
$r\ge V/K^2$ translates on every torus, without a divisibility assumption.

Let $E_i$ require precisely the local occupation on *all* plaquettes touching
the links of copy $i$, hence zero on the unused ones, and any specified label.
Use the test function $\prod_i(1-2\mathbf1_{E_i})$. Its modulus is one, so its
weighted sum is at most $Z_{\rm abs}$. Expand the product over subsets $J$ of
the copies. For the intersection of the selected events, disjoint link sets
let the Haar integrals and Taylor factors separate. The remaining sum is just
the Wilson partition function $Z_{\rm ext}(J)$ with all plaquette interactions
touching those copies omitted. Overlapping layers of prescribed zeroes do no
harm. In the labelled case this step uses a partial sum of projectors, leaving
a kernel at the selected links and identity operators elsewhere.

At most $4dK|J|$ plaquettes are deleted. Each changes the exponent by at most
$\beta$, pointwise. Consequently

$$
 Z_{\rm abs}\ \ge\ \sum_J (-2)^{|J|}(-a)^{|J|} Z_{\rm ext}(J)
 \ \ge\ Z\left(1+2a e^{-4dK\beta}\right)^r .
$$

Every term in the middle is positive. No hypothesis on independence of the
events under the absolute measure, decay of correlations, or convergence of
a cluster expansion enters. The activities in the two rows
come from the next two constructions.

### Why the absolute expansion converges

For $L\ge2$ every plaquette has mean trace zero. Integrating $e^x\ge1+x$
gives $Z\ge1$. The trace bound gives $|W_m|\le N^F$. The useful improvement
over counting independent color indices for the labelled sum is

$$
 \sum_\lambda |W_{m,\lambda}|\le (2N)^F .
$$

At fixed matrices absorb the two backward factors of a plaquette into its
second forward factor. This leaves a unitary matrix on each strand and a pair
of shared color indices between the two distinct forward links. For any
fixed labels the resulting graph contraction is bounded by the product of
Frobenius norms, by Cauchy–Schwarz on each shared index. This works also on
graphs with odd cycles and parallel edges. At a link with $k$ forward strands,
the orthogonal central projections have squared norms summing to $N^k$.
There are at most $2^k$ blocks, by bounding conjugacy classes of permutations
by compositions of $k$ (one class for $k=0$). Cauchy–Schwarz on labels and
$\sum k=2F$ give the stated bound, which survives the Haar integration.
Summing the exponential series gives the two lower bounds on $\sigma$.
Their constants are uniform in rank at fixed $\beta$.

## A two-plaquette disc gives a negative contracted weight

The earlier $SU(N)$ witness glues 34 plaquettes to a loop traversed twice, then
uses the determinant and $N-2$ additional plaquette copies. That construction
has order $N+32$ and generally carries nonzero link charge. To make a witness
valid for $U(N)$, one can instead add two copies of a disc with the opposite
orientation. The [earlier note](../conjectures/dual_yang_mills_weights.md)
suggests this idea. A single filling plaquette would give **zero**. Two suffice.

Our sheet has 26 distinct faces in a box of $3\times3\times2\times2$ sites.
Its 25 gluings leave the word $(AB)^2$, where $A$ and $B$ are the holonomies
of neighboring plaquettes based along their common seam. Occupy each of
these two plaquettes twice in reverse. All links now have zero net charge.
Each of $A,B$ contains a free Haar variable absent from the other. The answer is

$
\begin{aligned}
 W &= N^{-25}\int\!\!\int\operatorname{tr}((AB)^2)
        \overline{\operatorname{tr} A}^{\,2}
        \overline{\operatorname{tr} B}^{\,2}\,dA\,dB \\
   &= N^{-25}\left(\frac{1}{N(N+1)/2}-\frac{1}{N(N-1)/2}\right)
    = -\frac{4}{N^{26}(N^2-1)} .
\end{aligned}
$

The sign comes from the smaller dimension of the alternating square.
Indeed the trace of the square is the difference of the symmetric and
alternating characters, whereas the square of the trace is their sum.
Convolution weights each by the reciprocal dimension. Lean derives the
same integral directly from the two-pair Haar identity. The Taylor factor
is $t^{30}/4$. Only 53 links are occupied. This gives a fixed order and
smaller support than the earlier rank-dependent witness, without any
claim of minimality.

There is also a **binary witness for every rank**. Replace one copy of
each filling plaquette by the other five faces of a cube, using distinct
transverse directions. Neither cap touches a new link of the other surfaces.
Gluing each cap costs $N^{-4}$. Thus the 38 distinct plaquettes have weight
$-4/[N^{34}(N^2-1)]$. They fit in $3^4$ sites. Both box certificates include
the orientations, gluing order and link checks in `DoubleDisc.lean`. The
polynomial verification below uses no gluing order.

## A single link creates a factor of $N$

Take the union of the five elementary cubes with lower corners
$(0,0,0),(0,0,1),(0,1,0),(1,0,1),(1,1,0)$. Embed in the first three axes.
Use the 22 outward boundary plaquettes once each, with the common interior
faces removed. The only link with four incident faces runs from $(1,1,1)$ to
$(2,1,1)$. The other 42 occupied links have two incident faces. Only the first
link has a label choice. The alternating and symmetric contributions are

$$
 W_-=-\binom N2 N^{-21},\qquad
 W_+=\binom{N+1}2 N^{-21},\qquad
 W=N^{-20},\qquad |W_-|+|W_+|=N^{-19}.
$$

A geometric way to see the sign is to pair the four sheets around the
occupied sectors or around the empty sectors. The two choices give one and
two color loops at one endpoint and two and one at the other. The product
of the two differences is negative. The sum of the two blocks is positive.

The Lean proof instead glues the plaquettes along 21 ordinary links. With
no cut the final word reduces to the identity, contributing $N$. Cut the
forward strands at the contact, replacing $U$ by $V$, and set $C=VU^{-1}$.
The word becomes $C^2$. A determinant moment realizes the alternating
projector by inserting the kernel $\binom N2(\operatorname{tr} C)^{N-2}$.
The remaining integral of $\operatorname{tr}(C^2)(\operatorname{tr}C)^{N-2}$
over $SU(N)$ is $-1$. There are at most two labels, so this determines the
other contribution. The order 22 is independent of rank. No minimality is claimed.

## A positive basis for cubical boundaries

Take an arbitrary subset of $C$ elementary cubes on the three-torus. Occupy
its $A$ boundary plaquettes once with the outward orientation. For $SU(2)$
each face can be reversed independently. Write $S$ for the number of singular
links, those incident to four boundary faces. Each other occupied link has
two faces. For $L\ge2$ the exact bounds are

$$
 \max\{ N^{-4C},N^{-4A/3}\}\le W
 \le 2^{S/3} N^{-2A/3}\le (2/N^2)^{A/3}.
$$

The construction works in the presence of self-contacts and for disconnected
regions. It does not cover arbitrary multiplicities or surfaces carrying
nonzero homology. The sign of general contracted weights in $d=3$ remains open.

At a singular link let $X,Y$ pair the sheets around the occupied and empty
sectors respectively. The two-pair Haar integral in an orthogonal basis is

$$
 \frac1{N^2}\left(X\otimes X+
        \frac{(NY-X)\otimes(NY-X)}{N^2-1}\right).
$$

Thus just one bit at each such link chooses the second term. For a vertex $v$,
let $b$ be the set of incident singular arms where that bit is set. Let
$\ell_v(D)$ count color loops using $Y$ on $D$ and $X$ elsewhere, with the
ordinary arms paired uniquely. The local polynomial and exact contraction are

$$
 P_v(b)=\sum_{D\subseteq b}(-1)^{|b|-|D|}N^{|D|+\ell_v(D)},\qquad
 W=N^{-2A}\sum_{B\subseteq\{\text{singular links}\}}
       (N^2-1)^{-|B|}\prod_v P_v(B\cap v).
$$

Lean also carries dummy colors on unused faces and divides out the corresponding
powers of $N$. There are 256 choices of the eight neighboring cube occupations
and 656 allowed local channel entries. In every case $P_v(2+y)$ has nonnegative
integer coefficients in $y$. This finite polynomial check is kernel-verified.
The all-first term is strictly positive.

For the lower bounds let $a_v$ count incident boundary plaquettes, $c_v$
incident occupied cubes, $\ell_v=\ell_v(\varnothing)$, and $\ell'_v$ the
corresponding count for the complement. Keeping the first term and using
$2\ell_v+c_v\ge a_v$ gives the cube bound. Reversing the whole interface
conjugates the weight and hence preserves it. Taking the geometric mean of
the two first terms and using $3(\ell_v+\ell'_v)\ge a_v$ gives the area bound,
since $\sum_v a_v=4A$.

For the upper bound, give each endpoint half of the positive edge coefficient.
With $q_v=\max(0,\lfloor a_v/3\rfloor-2)$, a second polynomial check gives

$$
 \sum_b \frac{P_v(b)^2}{(N^2-1)^{|b|}}
 \le 2^{q_v}N^{\lfloor 2a_v/3\rfloor},\qquad
 3q_v\le\#\{\text{singular arms at }v\}.
$$

Use the same graph Cauchy–Schwarz inequality as for absolute convergence.
There are $2S$ singular arms in all. For **every even $L$**, selecting cubes
with at most one odd coordinate gives $2A=3V$ and $W=N^{-2V}$, saturating
the area lower bound. Selecting only all-even coordinates gives $4A=3V$,
$S=0$ and $W=N^{-V/2}$, saturating the regular upper bound. These families
fix the two powers of $N$ in the area estimates. The factor $2^{S/3}$ is
not claimed sharp.

## Reproduce

From the repository root with the pinned toolchain and prebuilt dependencies,

```sh
lake build LGTLean.Models.DualWeights.ResolvedSign LGTLean.Models.DualWeights.CubicalExamples \
  LGTLean.Models.DualWeights.CubicalUpperBound LGTLean.Models.DualWeights.ContractedSign
python3 scripts/numerics/check_double_disc.py
python3 scripts/numerics/check_cubical_weights.py
```

Both scripts use only the standard library and exact integers and fractions.
The first computes both four-dimensional examples by enumerating all $4^7$
row and column pairings at the seven four-strand links, contracting ordinary
links once. With $m$ mismatches between the endpoints, $\ell$ color loops
and $O$ ordinary links, each term is
$(-1)^m N^{\ell-m-O}(N^2-1)^{-7}$. The script checks the integer coefficients
of the resulting Laurent polynomials for all ranks at once.

The second independently enumerates the stars and contracts the two-state network.
It also counts loops in both projector pairings for the five cubes. For the
32 even-parity cubes of the $4^3$ box in a torus of extent 5 it gives
$W=2^{-128}\cdot1222251752/3^{19}$ at $N=2$. Six cubes face-adjacent to one
empty central cube give $W=N^{-24}(1+(N^2-1)^{-4})$ at $N=2,3,5$.
These last numerical cross-checks are distinct from the general Lean results.

The following entry points are in `LGT.DualWeights`. Use `#print axioms` on
any of them after importing the modules above, or `import LGTLean`.

| Result | Declarations |
|---|---|
| Wilson expansion, reality and phases | `hasSum_weight`, `hasSum_unitaryWeight`, `resolvedWeight_real`, `unitaryResolved_eq`, `hasSum_unitaryResolved` |
| Test and packing | `sign_test`, `sign_test_translates`, `exists_packing` |
| Volume bounds | `exists_averageSign_rate`, `exp_le_averageSign`, `exp_le_unitaryAverageSign`, `exists_resolvedAverageSign_rate`, `exp_le_resolvedAverageSign`, `exp_le_unitaryResolvedAverageSign` |
| Absolute summability | `sum_norm_resolvedWeight_le`, `summable_norm_resolved`, `summable_norm_unitaryResolved` |
| Two-plaquette disc | `integral_double_trace`, `DoubleDisc.weight_faces`, `DoubleDisc.balanced`, `DoubleDisc.exists_negative` |
| One contact | `Pinch.five_cubes`, `Pinch.exists_negative`, `Pinch.weight_occupation`, `Pinch.sum_norm_resolved` |
| Positive tensor network | `Cubical.boundary_formula`, `Cubical.channelWeight_nonneg`, `Cubical.weight_boundary_pos`, `Cubical.weight_boundary_two_pos` |
| Area estimates | `Cubical.weight_lower_cubes`, `Cubical.weight_lower_area`, `Cubical.weight_upper_singular`, `Cubical.weight_upper_area` |
| Saturating families | `Cubical.weight_hexagons`, `Cubical.weight_isolatedCubes` |
