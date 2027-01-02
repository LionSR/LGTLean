# Quantum doubles on a square torus

Fix a nontrivial finite group $G$ of order $q$, with no commutativity
assumption. Put $N=2L^2$ and let $W$ be the quantum double ground space.
The $N$ registers live on the links. All the costs below are for finite
circuits. A two-register gate may be any unitary on that pair. Distances
are measured [between link origins](../../LGTLean/Gauge/Lattices/TorusDistance.lean).

[Depth and energy](double_energy.md) gives complementary bounds on the probability
of passing the local checks, including at very small success probabilities.

## What a set of registers can see

* A set $D$ has maximally mixed reduced density in **every** ground state
  exactly when $D$ is a forest on both the primal and dual lattice.
  [`uniform_iff_twoForests`][forests] includes the nonabelian case.
  The forward implication uses two witnesses. For the reverse implication,
  the first forest gives uniform weights by local gauge changes. The second
  makes flat completion unique and kills off-diagonal entries. The same
  proof gives the transition formula for arbitrary pairs of code vectors.
  This characterizes maximal mixing, a stronger property than being a correctable
  erasure.
* A simultaneous spanning tree gives $L^2-1$ maximally mixed registers.
  The [largest squared overlap][product] of any code state with any
  pure product is exactly $q^{1-L^2}$. An orbit of a trivial flat field
  attains it.
* On a [cross][extract] of $4L-2$ links, a coherent circuit exposes
  the logical information in two corner registers, with a common residual
  vector. Its [recovery theorem][recover] allows an arbitrary finite reference.
  Some cross avoids [any fewer than $L$ erased links][sparse].
  [`Cross.distance`][distance] proves detection distance exactly $L$ for
  every tolerance in $[0,1)$. A unitary supported on a winding cycle
  separates two ground states with expectations $+1$ and $-1$.
* A reader given fewer than $2L$ links has worst-case trace-distance error
  [at least $1/2$][minimum] even for a nonlinear reconstruction, as some
  winding cycle is missed. The exact minimum size of a reader between $2L$
  and $4L-2$ is left open.

## Pair gates on the physical registers

Let $S(L,t)=\lfloor\log_2\min(L,t)\rfloor+\lceil L/t\rceil$.
All of these upper bounds use the physical registers alone.

| Task | Maximum pair range | Depth at most | Number of gates at most |
|---|---|---|---|
| [Prepare any specified ground vector][physical] | 2 | $3L+2$ | $3L^2+2L$ |
| [Prepare with variable range][upper] | $t\ge2$ | $6S(L,t)+2$ | $4L^2+4L-3$ |
| [Read out on a cross][extract] | $t\ge1$ | $4S(L,t)$ | $10L-8$ |
| Same readout | 1 | $2L$ | $6L-4$ |

A useful primitive is the [ordered scan][scan] on in-place registers.
For $m$ differences, $k$ binary stages in each direction and a middle
serial sweep cost at most $\lfloor m/2^k\rfloor+2k$ layers and
$2m-\lfloor m/2^k\rfloor$ pair operations. The operation can be group
division. Maintaining the order of the factors allows coherent gauge
transport for noncommuting elements. Reversal implements a prefix product.

### How close are the depth bounds?

Choose any nonzero target subspace of $W$. Success means expected projection
weight at least $F$ in the output density. Let $d$ be the smallest depth of
a nonadaptive channel from a separable input, allowing arbitrary finite local
dimensions and discarded environments. Let $u$ be the minimum using unitaries
on the physical registers. For $L\ge4$, $t\ge2$ and $1/2\le F\le1$,
[`Cross.optimum_depth`][depth] gives

$$
 S(L,t)\le9d,\qquad d\le u\le 6S(L,t)+2 .
$$

With unrestricted pair range the bounds are
$\lfloor\log_2 L\rfloor\le d+1$ and $u\le6\lfloor\log_2 L\rfloor+8$.
The lower bounds count the crosses a forward light cone can miss. A
dilation keeps the environment when comparing the two orthogonal inputs
to a readout test.

## Total operations with finite memory

[`CanReach`][cost] uses unrestricted pair range. After each layer a wire
may have dimension at most $q^b$. Input dimensions are unrestricted and
the input is separable. Adaptive choices are allowed. In the postselected
version the success probability must be positive, the fidelity test is
conditional, and only selected branches pay the work bound.

For $L>1$, $b\ge1$ and $1/q<F\le1$ the least work $w$ to reach a
nonzero subspace of $W$ is at least $N-1$, with equality for $b\ge2L$.
For $B=\min(b,2L)$, [`optimum_scale`][work] proves in either model

$$
 \frac{N}{12800}\le B^2\max(1,w+1-N)\le125 L^2 .
$$

Thus the number of operations above the minimum for large memory grows
as the inverse square of the available memory in group symbols, down to
the scale of one operation. The construction uses reversible sweeps of
tiles. For the converse, the wiring of a selected branch bounds Schmidt
rank across cuts. Many disjoint cuts of large rank cannot all pass
through the few wires of a circuit with nearly the minimum number of joins.
This result concerns total operations. The depth bounds above have their
own, nonadaptive, noise model.

[forests]: ../../LGTLean/Models/PureGauge/Double/UniformCriterion.lean
[product]: ../../LGTLean/Models/PureGauge/Double/Entanglement.lean
[extract]: ../../LGTLean/Models/PureGauge/Double/Cross/Program.lean
[recover]: ../../LGTLean/Models/PureGauge/Double/Cross/Decode.lean
[sparse]: ../../LGTLean/Models/PureGauge/Double/Cross/Sparse.lean
[distance]: ../../LGTLean/Models/PureGauge/Double/Cross/Distance.lean
[minimum]: ../../LGTLean/Models/PureGauge/Double/Cross/Minimum.lean
[physical]: ../../LGTLean/Models/PureGauge/Double/Physical.lean
[upper]: ../../LGTLean/Models/PureGauge/Double/DepthUpper.lean
[depth]: ../../LGTLean/Models/PureGauge/Double/Cross/DepthScale.lean
[scan]: ../../LGTLean/Net/Routing/Scan.lean
[cost]: ../../LGTLean/Net/Routing/Preparation.lean
[work]: ../../LGTLean/Models/PureGauge/Double/WorkScale.lean
