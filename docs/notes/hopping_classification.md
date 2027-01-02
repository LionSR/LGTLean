# The simultaneous real hopping algebra of a connected graph

**Full control in all weights at once is equivalent to an odd cycle and a vertex of degree at least three.**
The two may be far apart. This criterion applies to connected simple graphs on $n\ge4$ sites. The proof
extends the [triangle theorem](../conjectures/number_conserving_rotations.md) in LGTLean.
The Lean entry point is [HoppingClassification](../../LGTLean/Net/HoppingClassification.lean),
in the namespace `ManyBody.Hopping`. The main results are `full_iff` and `classification`.

## Model and statement

Use the real vector space with orthonormal basis $e_S$ indexed by subsets of the vertex set $V$.
For each edge independently take

$$
A_{ij}=\sigma_i^+\sigma_j^--\sigma_i^-\sigma_j^+
=\sum_{U\subseteq V\setminus\{i,j\}} R_{U+i,U+j},
\qquad R_{S,T}=e_Se_T^\top-e_Te_S^\top.
$$

Here $U+i$ means $U\cup\{i\}$. Both orientations give the same real span.
There are no Jordan–Wigner strings in these controls. The object being classified is the real Lie
subalgebra generated under linear combinations and commutators on the **whole** occupation space.
In Lean, `algebra G` abbreviates `LieSubalgebra.lieSpan ℝ _ (edgeRot G)` from [HoppingGraph](../../LGTLean/Net/HoppingGraph.lean).
Write $D_k=\binom nk$. Weights zero and $n$ are trivial. A branching vertex has at least three neighbours.

| Graph | Simultaneous algebra | Action |
| --- | --- | --- |
| Path | $\mathfrak{so}(n)$ | The same site rotation acts on all exterior powers |
| Cycle | $\mathfrak{so}(n)\oplus\mathfrak{so}(n)$ | One factor on odd exterior powers and the other on even exterior powers |
| Branching, nonbipartite | $\bigoplus_{k=1}^{n-1}\mathfrak{so}(D_k)$ | Independent real skew matrices on all weights |
| Branching, bipartite with colours $A,B$ | $\bigoplus_{1\le k<n/2}\mathfrak{so}(D_k)$ plus the middle term below | Signed complement fixes the action on weight $n-k$ from weight $k$ |

There is no middle term for odd $n$. For even $n$ put $r=D_{n/2}/2$. The independent middle term is
$\mathfrak{so}(r)\oplus\mathfrak{so}(r)$ when $|A|$ is even and the realification of
$\mathfrak{su}(r)$ when $|A|$ is odd. The parity is independent of the colouring
(`phase_independent`). In particular, the latter case excludes the central imaginary scalar.
These are statements about generators. They give no synthesis depth, efficiency, or trainability bound.

## How to get all the masks

Write $L_{ij}(m)$ for the exchange with each term multiplied by
$\chi_m(U)=(-1)^{\sum_{x\in U} m_x}$. A bit mask is zero on its two endpoints.
The [commutator calculation](../../LGTLean/Net/HoppingMask.lean) gives, for distinct $i,j,k$,

$$
[L_{ij}(m),L_{jk}(q)] = L_{ik}(b),\qquad
 b_j=1\oplus m_k\oplus q_i,\qquad
 b_x=m_x\oplus q_x\quad (x\notin\{i,j,k\}).
$$

For an empty shared site the forward product contributes. For an occupied shared site the reverse
product contributes with a minus sign, and the two masks see the displaced endpoint bits. This is
`dressed_chain`. Along any simple path it gives some mask for each pair.

Suppose $u$ has neighbours $a,b,c$. For the pair $a,c$ one obtains the mask $\{u\}$ by going
through $u$. Going via $b$ using the two masks $\{u\}$ on $a,b$ and $b,c$ gives $\{b\}$.
Starting with **any** mask on $u,a$, commute out to $u,c$ using the first, then back using the second.
The formula toggles precisely $b,c$. No non-edge is assumed among the leaves.

A reversible move from $(i,j)$ to $(i,k)$ with any fixed mask on $(j,k)$ transports a difference
of masks by the transposition $(j\,k)$. To replace spectator $b$ by $c$ while keeping the other
spectator $a$ and endpoints $i,j$, move the second endpoint along $j,b,c,j$. This gives all two-bit
toggles on the first pair and transports them to every pair. See
[`flip_of_branching`](../../LGTLean/Net/HoppingBranch.lean). This proof needs neither a matrix
exponential nor a separate Lie-group closure theorem.

Fix a root $i$. Colour $j$ according to whether the **bare** exchange $A_{ij}$ is available, with
the root in the other class. For each graph edge $j,k$ away from $i$, reduce a mask on $i,j$ by
two-bit toggles until only $k$ may remain. Either $A_{ij}$ is available, or bracketing the singleton
mask with $A_{jk}$ gives $A_{ik}$. If both are available, the graph of available bare exchanges
contains a triangle and contains the original connected graph. The existing theorem
`ManyBody.lieSpan_pairRot` now applies. Otherwise the colouring is proper, proving the nonbipartite
case by contradiction. `odd_cycle_iff` also checks the passage from odd closed walks to simple cycles
by cutting a shortest odd closed walk at a repeated vertex.

### Check on the signed-swap argument

With the orientation above a quarter turn negates the input $10$ and swaps $10,01$.
Its sign bit is $x_i+x_i x_j$ over $\mathbb F_2$. The three swaps $au,ub,au$ cross the original
pairs $au,ab,ub$. Commuting that word with $uc$ cancels the $uc$ terms and replaces $u$ by $c$
in one copy of the three crossings. The quadratic remainder is $(x_a+x_b)(x_u+x_c)$.
For a path lift of a closing edge each endpoint crosses every internal label once, and the direct
swap cancels the one endpoint-endpoint crossing. An odd cycle has an odd number of internal
labels, so the endpoint degrees are odd and all other degrees are even. The sign difference across
an exchange has spectator parity equal to the sum of its two quadratic degrees modulo two.
The linear part only contributes a constant. These checks agree with the direct commutator proof.
The group-word calculation here is a paper check. Lean uses the shorter route above.

## Signed complement and the trace test

Set $\eta_S=(-1)^{|S\cap A|}$, $d=(-1)^{|A|}$, and $J e_S=\eta_S e_{S^c}$.
Thus $J=CZ_A$, differing from $Z_A C$ by the scalar $d$, which changes neither the centralizer
nor the zero-trace condition. We have $J^2=dI$. Complement reverses an exchange and the colour sign
negates it again. For a real matrix $M$ the [exact membership test](../../LGTLean/Net/HoppingBipartite.lean)
`mem_iff` is

$$
 M^\top=-M,\qquad M_{ST}=0\ \text{if }|S|\ne |T|,\qquad
 M_{S^c T^c}=\eta_S\eta_T M_{ST},\qquad
 \operatorname{tr}(JM)=\sum_S\eta_S M_{S,S^c}=0 .
$$

The last constraint holds on the generators since a single exchange changes just two bits.
Cyclicity and $[J,M]=0$ preserve it under brackets. Only the middle weight can contribute.
For $d=-1$, taking $J$ as multiplication by $i$ gives
$\operatorname{tr}_{\mathbb C} M=(\operatorname{tr}_{\mathbb R} M-i\operatorname{tr}_{\mathbb R}(JM))/2$.
Vanishing of the real trace alone would leave the central direction.

For sufficiency, take a dressed exchange and successively project onto equal or unequal spectator
bits with $(1\pm Z_a Z_b)/2$. The two terms needed at each step are available by toggling the mask.
All pair comparisons determine a spectator string up to simultaneous complementation.
Skewness and the signed complement equation fix the remaining coefficient. Thus one gets

$$
 P_{ST}=R_{ST}+\eta_S\eta_T R_{S^c,T^c}
$$

for every single exchange, supported only on that edge and its complement
([`paired_edge`](../../LGTLean/Net/HoppingIsolation.lean)). Reduce $|S\setminus T|$ one exchange at a time,
moving an occupied site outside $T$ to an empty site in $T$. The new configuration shares a site
with $T$ and cannot be its complement. For endpoints in distinct complement pairs the cross terms
vanish, so $[P_{SU},P_{UT}]=P_{ST}$. This also works at half filling.

For the last step to a complement set $D_S=\eta_S P_{S,S^c}$. For distinct middle orbits,

$$
 \eta_S [P_{ST},P_{T,S^c}]=D_S-D_T .
$$

The difference is zero for $d=1$ and spans precisely the trace-free diagonal directions for $d=-1$.
To see that nothing else is missing, expand $4M=\sum_{S,T} M_{ST}P_{ST}$. Fix one middle
representative $U$ when the middle exists. In each complementary term replace $D_S$ by $D_S-D_U$.
The total correction is the twisted trace times $D_U$, hence zero. This argument proves sufficiency
without a quotient graph.

For comparison, the proposed double-cover proof also works. The Johnson graph is connected by
the exchange procedure above. Complement acts freely on vertices and no edge joins complements
for $n\ge4$. Each edge orbit thus has exactly one lift at each chosen endpoint representative.
Parallel edges must be kept. A spanning tree permits representatives with same-sheet lifts along
it, and connectivity upstairs forces an opposite-sheet lift elsewhere. At $n=4$ the six middle
configurations give three pairs, with two parallel edges between each pair of orbits. The direct
bracket proof handles this case without a separate simplicity assumption on the quotient.

## Reading the independent factors

Choose the smaller configuration in each complement pair. At a tie choose the configuration
containing a fixed vertex $t$. In the basis $e_S,J e_S$ grouped by sheet, a commuting matrix has form

$$
 \begin{pmatrix}X&dY\\Y&X\end{pmatrix},\qquad
 X^\top=-X,\quad Y^\top=-dY,\quad \operatorname{tr}Y=0.
$$

The [block parametrization](../../LGTLean/Net/HoppingBlocks.lean) is faithful
(`assemble_injective`), and `assemble_mul` checks multiplication. Number conservation allows $X$
only within a weight and $Y$ only at half filling. `lower_sector` realizes an arbitrary skew block
on any lower weight with just its forced partner. On the [middle representatives](../../LGTLean/Net/HoppingMiddle.lean),
`card_middle` gives $2r=D_{n/2}$. The normalized sum and difference basis for $d=1$ gives $X+Y,X-Y$,
with independent inverse half-sums. For $d=-1$ the complex matrix $X+iY$ is skew-Hermitian
and traceless. `middle_split` and `middle_complex` give the exact tests for independently supported
middle matrices. `Blocks.shape` checks necessity even when the lower blocks are present.

## Paths and cycles

A longest simple path exhausts a connected graph with maximum degree two. An unused neighbour at
an end would extend it, while an interior vertex already has two neighbours. The only possible
extra edge joins the ends. This is [the ordering lemma](../../LGTLean/Net/HoppingOrder.lean).

In increasing occupied monomials the exterior action of a site rotation has sign $(-1)^m$,
where $m$ counts occupied sites strictly between the endpoints. This sign is one on consecutive
sites. The mask formula gives the site rotation relations. Jacobi, applied with both orientations
of a disjoint second pair, gives zero commutator. The [ordered action](../../LGTLean/Net/HoppingWedge.lean)
checks the Lie map in these matrix coordinates. Weight one detects every skew matrix.
More generally, `Layout.wedge_sector_injective` proves faithfulness at each nontrivial weight
by choosing $k-1$ spectators outside any two endpoints.

The closing edge differs from the ordered action by $(-1)^{k-1}$ at weight $k$ on each active
exchange. With diagonal rotations from the path, one anti-diagonal rotation propagates to all
pairs by moving one endpoint and then the other. Half-sums separate the two copies. Weight two
detects the even copy by inserting any third occupied spectator. See
[`Layout.cycle`](../../LGTLean/Net/HoppingCycle.lean) and `Layout.parity_injective`.
Neither action contains a coordinate rotation between two disjoint two-element sets. On bipartite
graphs independent control of weights one and $n-1$ already violates signed complement.
These obstructions give necessity in `full_iff`.

## Small checks

* For $K_{1,3}$ the centre alone is a colour class. At weight two $r=3$ gives dimension
  $3^2-1=8$, and the paired first and third weights add six. Total $14$.
* For $C_5$ the two site copies give $20$. A leaf attached to $C_5$ gives a triangle-free
  six-vertex graph with independent dimensions $15,105,190,105,15$, summing to $430$.
* Six vertices with edges $01,02,03,04,45$ have a colour class $\{0,5\}$.
  The two lower factors give $15+105$ and the middle gives $2\binom{10}{2}=90$.
  For $K_{1,5}$ the same lower factors and $10^2-1=99$ give $219$ instead.

The [sparse rank check](../conjectures/numerics/hopping_classification.py) uses only the Python
standard library. It brackets a basis with the original edge matrices until row reduction adds no
new vector. Jacobi ensures stability under the whole generated algebra. It uses exact arithmetic
modulo 101 and computes every labelled graph separately. The six cases on six vertices are listed
in the script. These finite-field ranks are cross-checks, independent of the real proof.

| Sites | Connected graphs checked | Path | Cycle | Full | Paired without middle | Paired plus split | Paired plus complex |
| --- | ---: | --- | --- | --- | --- | --- | --- |
| 4 | 38 | 12 × 6 | 3 × 12 | 19 × 27 | — | — | 4 × 14 |
| 5 | 728 | 60 × 10 | 12 × 20 | 521 × 110 | 135 × 55 | — | — |
| 6 | 6 | 1 × 15 | 1 × 30 | 2 × 430 | — | 1 × 210 | 1 × 219 |

Each entry gives the number of graphs times the simultaneous rank.

## Relation to the literature

* [Reja, arXiv:2610.07173v1](https://arxiv.org/abs/2610.07173v1), `main.tex` lines 154, 174, 286–301 and 394–417.
  The XXZ single-excitation gates use the spin exchange above, up to scale. The table concerns
  fixed-weight rings and one extra next-nearest bond. A fixed parity absorbs the boundary sign.
  A simultaneous calculation must keep it. The Hubbard controls are outside this result.
* [Monbroussou et al., arXiv:2309.15547v4](https://arxiv.org/abs/2309.15547v4),
  `Quantum.tex` lines 239–269, discuss the dependence of the RBS Lie dimension on connectivity
  and distinguish fermionic beam splitters. The graph dependence is left open there.
* [Stergiou and Sawaya, arXiv:2605.00979v2](https://arxiv.org/abs/2605.00979v2),
  `lie_qc.tex` lines 217–239 and 274–284, use all pairs to isolate a transition at fixed particle
  number and discuss the adjacent-only restriction. Their use of a native bare exchange on each
  pair is precisely the step that requires a graph argument here.
* [Kökcü et al., arXiv:2409.19797v1](https://arxiv.org/abs/2409.19797v1),
  `main.tex` lines 262 and 1715–1719, find a related dichotomy for sets of individually available
  Pauli strings. They explicitly distinguish a fixed linear combination. Here the two strings in
  $i(X_iY_j-Y_iX_j)$ form one control per edge, up to a common nonzero scalar.
* [Brod and Childs, arXiv:1308.1463v1](https://arxiv.org/abs/1308.1463v1),
  `Matchgates_in_arbitrary_graphs_arXiv.tex` lines 88–95 and 337–351, study encoded
  computational universality of matchgates and the symmetric XY interaction. An encoding can be
  universal even when real simultaneous weight control fails.

No priority claim is implied. The proofs use the actual occupation matrices throughout. The
ordered wedge and complex identifications are given by explicit matrix formulas, without an
abstract exterior-algebra or Lie-group construction.

## Reproduction

From the repository root with its pinned Lean toolchain, run

```sh
lake exe cache get
lake build LGTLean.Net.HoppingClassification
python3 docs/conjectures/numerics/hopping_classification.py
python3 scripts/fetch_papers.py 1308.1463 2309.15547 2409.19797 2605.00979 2610.07173
python3 scripts/check_citations.py
python3 scripts/check_paper_gaps.py
```

The root `LGTLean` imports the classification. The five paper downloads are needed only to verify
the cited source locations. The citation checker also reports unrelated papers absent locally.
