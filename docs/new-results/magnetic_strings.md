# Static strings with a magnetic interaction

A long electric string can sit on many shortest paths. A plaquette that
moves one such string into another can split the ground energy at first
order. When must the shift instead be quadratic, with an error per unit
length independent of the rest of the lattice?

The answer here uses two facts. A plaquette can erase an occupied link
only at the defining Casimir. And a height cut crossed by just one
occupied link fixes its center charge. For higher exterior charges those
facts exclude the same process. For a fundamental string it suffices to
have a transverse edge on each plaquette. The proof counts how many
separated plaquettes are occupied, so an excursion to a more expensive
electric configuration gets a small weight. It requires neither a
unique shortest path nor a small norm for the sum of the interactions.

## Main bounds

Take a finite lattice with compact group $SU(N)$, $N\ge2$. Normalize
$\operatorname{Tr}(T_iT_j)=\delta_{ij}/2$. Use the untruncated Hamiltonian

$$
 H=\sum_e w_e C_e+
   \sum_i\big(\beta_i\operatorname{Tr} U_i+
               \overline{\beta_i}\,\overline{\operatorname{Tr} U_i}\big)
$$

on gauge-invariant states, where $C_e$ is the positive electric Casimir.
Put static sources in $\bigwedge^a\mathbb C^N$ and its dual at distinct
connected vertices $x,y$. Let $V_a$ be the difference of the energy
infima with and without the sources, for the **same** magnetic
coefficients. The variational spaces are on the representative-function
core. Write

$$
 C_a=\frac{N+1}{2N}a(N-a),\quad C_F=C_1,\quad
 m_a=\min(a,N-a),\quad \alpha=\frac{N+1}{N}.
$$

Subscripts are residues modulo $N$. In particular $C_0=0$.
The conventions follow [Zohar, Cirac and Reznik, Eqs. (72)–(73)](https://arxiv.org/pdf/1503.02312)
for the Hamiltonian and flux-string picture and
[Lucini and Teper, Appendix A.3, Eqs. (56)–(59)](https://arxiv.org/pdf/hep-lat/0107007)
for the exterior Casimir. The library's earlier electric results give
the exact cost and multiplicity at $\beta=0$. This note concerns the
interacting Hamiltonian at fixed lattice spacing.

### A bound uniform in rank and charge

Use $w_e=g^2/2$, $\beta_i=-1/(2g^2)$, $g^2>0$. Let every plaquette
be a closed trail of length at most four and let at most $2b$
plaquettes contain any edge. Suppose there is an integer height $\phi$
with steps at most one on links, $\phi(x)=0$, $\phi(y)=R$ for $R$
the shortest distance, and a constant-height edge on each nonempty
plaquette. For example take an axial pair in an open hypercubic box
or torus and $b=d-1$ in $d$ spatial dimensions. Use the coordinate or
the distance on the coordinate circle. The latter works also for an
antipodal pair. Define

$$
 \theta_b(g)=\left(\frac{256\,\mathrm e\, b}{3g^4}\right)^2(16b+5).
$$

**Theorem.** If $8192\,\mathrm e\,b^2\le 3g^4$, then simultaneously
for every nontrivial charge and every rank,

$$
 (1-\theta_b(g))\,\frac{g^2}2 R C_a\ \le V_a\le\
 \frac{g^2}2 R C_a,\qquad 0\le\theta_b(g)\le\frac{21}{1024}.           \tag{1}
$$

In particular, the relative loss is $O(g^{-8})$ at fixed incidence.
The previous estimate for fundamental sources from
[ClassicalStrongCoupling](../../LGTLean/Models/YangMills/ClassicalStrongCoupling.lean)
has relative loss $32\,\mathrm e\,N b/(C_F g^4)$ under a milder
coupling condition. The new power of $g$ cannot be improved for the
whole class in (1), as shown analytically by a
[chain of squares](square_chain.md). The constants in (1) are sufficient.

[UniformPotential](../../LGTLean/Models/YangMills/ExteriorFlux/UniformPotential.lean)
proves `exteriorPotential_uniform`. Independently,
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

### Binding and the first correction to the ratio

For $N\ge3$ and $(N-1)\theta_b(g)<1$, every splitting
$a=\sum_{i=1}^s a_i\ne0$ with $s\ge2$ and all $a_i\ne0$ satisfies

$$
 V_a<\sum_{i=1}^s V_{a_i}.
$$

All potentials refer to the same endpoints. This comparison concerns
separate string energies. It does not assert a decay rate or a bound
on scattering states of moving sources. The proof allows cancellation
and wrapping in $\mathbb Z/N$. At bounded incidence $g^8$ above a
constant times $N$ suffices, even for $a=2$. The threshold on
$\theta$ is sharp given only (1), since $C_2=2C_F(1-1/(N-1))$.

For all $N\ge2$ and $m=m_a$ we have the finite estimate

$$
 \left|(N-1)\left(m-\frac{V_a}{V_1}\right)-m(m-1)\right|
 \le 2m(N-1)\theta_b(g).                                           \tag{2}
$$

Thus at fixed positive $a$ and bounded incidence, if $N\to\infty$
and $N/g^8\to0$, then $N(a-V_a/V_1)\to a(a-1)$ even for changing
volumes and separations. This is a joint limit with growing bare
coupling. It does not determine the large-rank expansion at fixed
't Hooft coupling. See [Greensite, Lucini and Patella](https://arxiv.org/abs/1101.5344)
for the distinction between large-rank statements about string
energies and about correlation functions.

The elementary input to binding is a lower bound
$\sum_i C_{a_i}\ge C_a+2p_a$, where

$$
 p_a=
 \begin{cases}
 \alpha(m_a-1)/2 & m_a\ge 2,\\
 C_F/2 & m_a=1.
 \end{cases}
$$

Indeed $C_a\le 2(N-2)p_a$ for $N\ge3$. For $m=m_a\ge2$ this is just
$2(N-2)(m-1)-m(N-m)=(m-2)(N+m-2)\ge0$. For $m=1$ use $N\ge3$.
So $C_a$ is at most $(1-1/(N-1))\sum_i C_{a_i}$. To get (2), observe
that $C_a/C_F=m-m(m-1)/(N-1)\le m$ and division of the intervals in
(1) costs at most $\theta/(1-\theta)\le2\theta$ in relative error.
[RelativeBinding](../../LGTLean/Models/YangMills/ExteriorFlux/RelativeBinding.lean)
proves the implications for arbitrary tables of energy estimates.

