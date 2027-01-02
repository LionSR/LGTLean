# Static strings with a magnetic interaction

A long electric string can sit on many shortest paths. A plaquette that
moves one such string into another can split the ground energy at first
order. When must the shift instead be quadratic, with an error per unit
length independent of the rest of the lattice?

For a quark and antiquark separated along a lattice axis, every
plaquette contains a transverse link. Gauss' law already costs one
excited longitudinal link per step. An excited transverse link costs
extra energy. Counting separated occupied plaquettes lets us use this
extra energy to pay for magnetic mixing. The argument requires neither
a unique shortest path nor a small norm for the sum of the interactions.

## Main bounds

Take a finite lattice with compact group $SU(N)$, $N\ge2$. Normalize
$\operatorname{Tr}(T_iT_j)=\delta_{ij}/2$. Use the untruncated Hamiltonian

$$
 H=\sum_e w_e C_e+
   \sum_i\big(\beta_i\operatorname{Tr} U_i+
               \overline{\beta_i}\,\overline{\operatorname{Tr} U_i}\big)
$$

on gauge-invariant states, where $C_e$ is the positive electric Casimir.
Put a quark and an antiquark at distinct connected vertices $x,y$.
Write $V_F$ for the difference of the physical energy infima with and
without these sources, for the **same** magnetic coefficients. The
variational spaces are on the representative-function core. The
fundamental Casimir is $C_F=(N^2-1)/(2N)$.

The conventions follow [Zohar, Cirac and Reznik, source lines 699 and 1127–1157](https://arxiv.org/pdf/1503.02312)
for the Hamiltonian and flux-string picture and
[Lucini and Teper, Appendix A.3, Eqs. (56)–(59)](https://arxiv.org/pdf/hep-lat/0107007)
for the exterior Casimir. The library's earlier electric results give
the exact cost at $\beta=0$. This note concerns the
interacting Hamiltonian at fixed lattice spacing.

### A bound uniform in rank, distance and volume

Use $w_e=g^2/2$, $\beta_i=-1/(2g^2)$, $g^2>0$. Let every plaquette
be a closed trail of length at most four and let at most $2b$
plaquettes contain any edge. Suppose there is an integer height $\phi$
with steps at most one on links, $\phi(x)=0$, $\phi(y)=R$ for $R$
the shortest distance, and a constant-height edge on each nonempty
plaquette. For example take an axial pair in an open hypercubic box
or a torus of side at least two and $b=d-1$ in $d$ spatial dimensions. Use the coordinate or
the distance on the coordinate circle. The latter works also for an
antipodal pair. Define

$$
 \theta_b(g)=\left(\frac{256\,\mathrm e\, b}{3g^4}\right)^2(16b+5).
$$

**Theorem.** If $8192\,\mathrm e\,b^2\le 3g^4$, then simultaneously
for every rank,

$$
 (1-\theta_b(g))\,\frac{g^2}2 R C_F\ \le V_F\le
 \frac{g^2}2 R C_F,\qquad 0\le\theta_b(g)\le\frac{21}{1024}.           \tag{1}
$$

In particular, the relative loss is $O(g^{-8})$ at fixed incidence.
The previous estimate for fundamental sources from
[ClassicalStrongCoupling](../../LGTLean/Models/YangMills/ClassicalStrongCoupling.lean)
has relative loss bounded by $32\,\mathrm e\,N b/(C_F g^4)$ under
the milder condition $g^4\ge 320\,\mathrm e\,N^2 b/(N^2-1)$ on its square
lattices. That estimate also covers nonaxial pairs. The new power of $g$ cannot be improved for the
whole class in (1), as shown analytically by a
[chain of squares](square_chain.md). The constants in (1) are sufficient.

[TransverseString](../../LGTLean/Models/YangMills/TransverseString.lean)
gives the finite-lattice estimate with a rank-dependent constant.
The comparison $N/C_F\le 8/3$ gives (1).
[AxialHeight](../../LGTLean/Models/YangMills/AxialHeight.lean) supplies
the required height functions on open boxes and tori.
[QuadraticStringTension](../../LGTLean/Models/YangMills/QuadraticStringTension.lean)
proves (1) for the library's `quarkPair` on the actual boxes of
`openStaticPotential`, including $R=L$ for box radius $L$. Consequently,
taking either lower or upper limit in $L$ and then either lower or upper
limit of the potential divided by $R$ as $R$ grows gives a value in

$$
 \left[(1-\theta_{d-1}(g))\,\frac{g^2}2 C_F,\ \frac{g^2}2 C_F\right].
$$

This uses order properties of the limits. It leaves open the existence
of the thermodynamic and long-distance limits. The quark argument works
more generally for a compact matrix group with a center element acting
by a nontrivial scalar and the defining Casimir equal to the link gap.

## Why a local selection rule controls a long string

At a fixed electric cutoff, let $J$ denote the set of nonvacuum links
of a configuration. For a plaquette $i$ with link set $S_i$, choose a
nonempty set $M_i$ of marked links in $S_i$ when $S_i$ is nonempty.
A useful choice marks precisely the transverse links. If a matrix
element of a bare plaquette on a trail returns a link to the vacuum,
the incoming Casimir must be the defining Casimir. This follows by
moving the link multiplication to the other side of the inner product.
From the constant function it creates a matrix entry or its conjugate,
both with the same Casimir.

Let $A$ be a set of links meeting every nonempty plaquette, and use
$M_i=S_i\cap A$. An occupied marked link costs at least a gap $G$.
A term far from $B=J\cap A$ must fill all its marks. Simply counting
the marked links would allow one plaquette to remove many of them.
Instead count the largest family of occupied $M_i$ such that **no
single interaction meets two members**. Call this number $q(J)$.
One interaction can erase at most one member of the family. A bare
term far from $B$ increases the count by at least one whenever its
commutator contributes. Dressing by creation operators preserves the
excitations outside the term's support, and its remainder already costs
a second power of the interaction strength.

More precisely, take a link gap $c$, positive electric weights $w_e$,
$0<\Delta\le w_e c$, $0<G\le w_e c$, support size at most $k\ge1$,
incidence at most $d_0$ and $v\ge 2N|\beta_i|$ for each plaquette.
Set $\eta=2\mathrm e (\sqrt2)^k v d_0$ and assume
$(k+1)\eta\le\Delta$ and $4kd_0\eta\le G$. Weight each occupied-set
block by $\tau^{q(J)}$ with $\tau=2kd_0\eta/G$ for $\eta>0$.
At most $kd_0^2 |B|$ terms meet an interaction touching $B$. The error
in the dressed energy is bounded by

$$
 \eta\left[\left(\tau+\frac{(k+1)\eta}{\Delta}\right)|J|
                 +\frac{kd_0}{\tau}|B|\right]
 =\delta |J|+\frac G2 |B|,\qquad
 \delta=\eta^2\left(\frac{2kd_0}{G}+\frac{k+1}{\Delta}\right)
 \le\frac G2.
$$

The zero-interaction case uses the unweighted estimate. To pass from
cutoffs to the full theory, approximate the charged min–max level
and the pure vacuum in **one common cutoff**. The extensive vacuum
energy cancels there. Symmetry of the dressing and projection onto
joint electric eigenspaces give a physical electric configuration
witnessing the resulting estimate. Only finitely many joint energies
occur in a bounded window on a fixed finite graph, so the approximation
slack disappears.

Write $T=\sum_e w_e\xi_e$ for that electric energy and $U$ for its
part outside $A$. Then $T\ge G|J|$ and $T\ge U+G|B|$, whence

$$
 T-\delta |J|-G|B|/2\ge (1-\delta/G)U.
$$

This is the content of
[PlaquetteCover](../../LGTLean/Models/YangMills/PlaquetteCover.lean),
`exists_physicalLinkEnergies_of_cover`. Deleting electric terms on $A$
keeps the Gauss law on the **whole** graph. For a quark pair, every
height cut must still carry the central charge. The $R$ disjoint
cuts force at least $R$ excited links outside the transverse cover.
Set $G=\Delta=g^2C_F/2$, $k=4$, $d_0=2b$, $v=N/g^2$ and use
$N/C_F\le8/3$ to get (1). The upper bound uses a Wilson-line trial
on a scalar vacuum approximant. It does not require small magnetic
coupling.

## Scope and checks

The theorem concerns the untruncated Hamiltonian at fixed lattice
spacing. It gives an upper bound on the loss, without computing its
coefficient on a hypercubic box. No infinite-volume limit, continuum
limit or exact Casimir scaling at nonzero coupling follows. The
[separate square-chain argument](square_chain.md) shows a nonzero
quadratic loss on a special family of graphs and a linear one for
opposite endpoints. Its reduction to a cell and verification of the
block hypotheses are analytic. Lean checks the block inequalities and
the scalar consequences. The
[coefficient note](../paper-gaps/dprv02_string_coefficient.tex)
compares the rational expression in DPRV (3.14) with its printed
asymptotics.

Use the pinned Lean toolchain and the prebuilt Mathlib cache. From the
repository root run

```sh
lake build LGTLean.Models.YangMills.QuadraticStringTension \
  LGTLean.Models.YangMills.ExteriorFlux.SquareResponse \
  LGTLean.Net.QuadraticResponse
python3 scripts/numerics/check_magnetic_strings.py
python3 scripts/check_paper_gaps.py
```

The Python check enumerates all supports on a four-square ladder and
tests both full and transverse markings. It also checks the four
Casimir channels by exact Young-diagram arithmetic and brackets the
lowest eigenvalues in two finite compressions of the cell problem.
These finite checks are independent of the Lean proofs.
