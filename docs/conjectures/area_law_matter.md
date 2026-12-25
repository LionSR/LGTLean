# The area law with matter: plan and first obstacle

**Status, 2026-12-25: step 1 of the order below is proved in Lean**, for matter that commutes between vertices:
`LGT.YangMills.IsLinkBasis.exists_groundState_matter` (`Examples/CompactGroupMatter.lean`). For a compact matrix group with a gap `c > 0` of the
electric energy of a link, `320 e N B < Δ₀ ≤ a₀ c` and a mass of at least `Δ₀`, the Hamiltonian with plaquettes and hopping terms has a ground
state with a gap of at least `(4/5) Δ₀` on all states. It is gauge invariant, and its entropy on the sites in `A` is at most `C |∂A|`, for
every size of the lattice and without a cutoff. No gap and no penalty is assumed. An example are hard-core bosons in the representation of the group
(`isMassive_hardCore`). **The same with fermions is proved in Lean if the fermion parity is a gauge transformation**, for example for `SU(N)` with `N` even, with the gap
on the gauge-invariant states: `LGT.YangMills.IsLinkBasis.exists_groundState_fermions` and `LGT.YangMills.exists_fermionEntropy_le_specialUnitary`, see the section on fermions.
**For odd `N`, in particular `SU(3)`, the area law with fermions is open here.** Everything else in this file is a plan; nothing is proved in Lean unless a declaration is named.
The pure theory is in `area_law_compact_group.md`, the general theory in `area_law_general.md`.

**The Hamiltonian.** `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.) + Σ_v m_v + Σ_h t_h ψ†_x U_e ψ_y` on the square lattice, for a compact
matrix group. The matter space `M` of a vertex is finite-dimensional with a unitary action `Q` of the group, `m_v` commutes with `Q`,
and matter operators at different vertices commute (spins, hard-core bosons). `𝒢_v` is the divergence of the electric field,
`J_v = 𝒢_v + Q_v` the generator of the gauge transformations with matter, `P_v` the projection onto the states invariant at `v`.

## What carries over

| Part | Judgement |
|---|---|
| Hopping term as a local term | proved, `LGT.YangMills.MatterSites.isSiteTerm_hopping`: it is a sum of `N²` products of an entry of `U_e` and two bounded matter operators, and raises the height of one link by at most one |
| Mass term | bounded, one site, height zero |
| Finitely many group elements (`exists_finset_forall_norm_sq_le`) | the theorem is about any representation with `IsSlowRep`. The matter adds a bounded number to the size of the generators, so it should apply |
| Cost of a large charge (`charge_cost`) | the theorem allows matter spaces, but `couplingHamiltonian` has no hopping. See below |
| Projection from commuting vertex projections (`exists_projection_of_commuting`) | mentions no gauge theory |
| Ground state invariant, lowest energy on all states | **fails**, see the next section |

*Vertices as sites.* `IsPlanarHamiltonian` has one label set `κ` for all sites, but a link has infinitely many states and a vertex has
finitely many. Either the definition gets label sets that depend on the site, or every site gets the labels `κ × m`. In the second case a link carries
an idle matter factor and a vertex an idle link factor, both with a diagonal energy that vanishes at one state and is at least `Δ` at the others.
The ground state is then the old one times a product state, and its gap is at least the minimum of the old gap and `Δ`.

*Cost of a charge with hopping; paper argument.* `ψ†_x U_e ψ_y` commutes with the multiplication by entries of `U`, so the inequality
for the trial states `Σ_a U_{ab} Y_a` is unchanged. But `Σ_c 𝒢_v(T_c)²` no longer commutes with `H`, so that one cannot restrict to its
eigenvectors. `Σ_c J_v(T_c)²` does commute. The matrix `Σ_c T_cᵀ ⊗ J_v(T_c)` differs from the one with `𝒢_v` by a bounded matter term, and
taking its columns as the trial family changes the bound by a constant that depends on `Q` only. The cost still grows like
`√q`. It is measured from the least energy on **all** states.

## The first obstacle

In the pure theory the least energy is that of a gauge-invariant state (`LGT.YangMills.minMaxValue_physical_zero_eq_leastEnergy`),
by a positivity argument. With matter this is false, and the statement of `exists_finset_penalized_gap`, a penalty `λ ≥ 32 Δ` whatever the couplings, is
false with it.

*Example.* Gauge group `U(1)`, `n_v ∈ {0, 1}` particles of charge one, `H = a Σ_e E_e² - m Σ_v n_v`, `a, m > 0`, no hopping and no plaquette
terms, on a finite lattice. The Gauss law forces the total charge to vanish, so `n = 0` in every gauge-invariant state. The ground
state on them has `E₀ = 0`, and the gap is `a` times the length of a shortest cycle. The state with `n_v = 1` everywhere and no flux has
the energy `-m |V|`. The penalty gives at most `2 λ |s|` at each vertex, so `λ` has to grow with `m`.

So the penalty has to pay for the energy that violations of the Gauss law gain. What is needed is

**(S)** there is a `C`, independent of the lattice, such that for every set `S` of vertices and every `y` with `P_v y = 0` for `v ∈ S` and
`P_v y = y` for `v ∉ S`: `⟨y, H y⟩ ≥ (E₀ - C |S|) ‖y‖²`, with `E₀` the least energy on the gauge-invariant states.

`H` commutes with all `P_v`, and such `y` for different `S` are orthogonal and span the states. So (S) and a gap `Δ` on the
gauge-invariant states give the gap `Δ` on all states for `H + λ Σ_v (1 - P_v)` with `λ ≥ C + Δ`. We have no proof of (S). It is
a physical condition on the matter, static charges on `S` lower the energy by at most `C |S|`, and not expected for every Hamiltonian. For
many it is plausible, since a charge should change the energy by a bounded amount, but:

* the repair of a state at `v` by an operator on the matter at `v` costs a bounded energy (the hopping and the mass at `v`), as in
  `LGT.GaugeSystem.minMaxValueOn_withStatic_le`. It needs the matter to screen the charge. A finite `M` does not screen all charges, and for
  `U(1)` with `n_v ∈ {0, 1}` a full vertex cannot take another charge;
* `charge_cost` compares with the least energy on all states, not with `E₀`, and its trial states can violate the Gauss law at
  the neighbours of `v`.

A second, smaller point: `λ (1 - P_v)` is bounded, acts on the sites at `v` and does not raise a height, but it is not a sum of finitely many products
for an infinite group. With the penalty of a finite set `s` a state with large charges at many vertices of `S` gets nothing from the penalty there, while
the cost of a large charge applies to one vertex at a time. So (S) alone does not suffice for finite `s`, and one needs either
the cost of the charges at all vertices together, or an initial bound of the entropy that allows a number of products growing with the
cutoff. In the pure theory this does not arise, because `C = 0`.

*Another way out, on paper only.* The proof of the area law needs the gap on the space on which the approximate ground-state projection
acts. One could use `f(H)` together with the commuting projections `P_v` in place of penalties, so that a gap on the gauge-invariant
states suffices and (S) is not needed. The cost is the operator rank of the `P_v` at the cut, which for a compact group is finite only with a cutoff
and grows with it. This is worked out on paper in `physical_gap.md`: the rank is no obstacle, but the cutoff of the flux needs a bound of the mean electric energy of a link.

## Proposed order

1. **Strong coupling with massive matter, without penalty and without (S).** If `m_v` has one lowest state, invariant under the group, with a gap, and `t` and `β`
   are small compared with the gaps of `a E²` and `m`, the gap holds on **all** states for min–max values on the algebraic states:
   `LGT.GaugeSystem.KogutSusskind.IsWeak.add_gap_le_of_mem_minMaxBoundsOn` (`Reduction/ProductVacuum/DynamicalMatter.lean`), used for
   Yang–Mills in `Models/YangMills/DynamicalMatter.lean`, with fermions. For commuting matter **done**, with the ground vector in `ℓ²`: the gap from
   `LGT.LocalCutoff.exists_isGappedGroundState_of_isWeakCoupling_symm`, a statement on local terms on any set of states of a site
   (`Reduction/WeakCouplingGroundState.lean`, `Reduction/GroundStateSymmetry.lean`), and the terms from `Models/YangMills/MatterSites.lean`.
   *Labels of the sites:* `κ × m` for all sites, with idle factors, whose on-site energy is at least the gap off one state. The ground state
   vanishes where an idle factor is in another state, so the entropies are those of the theory without idle factors
   (`LGT.YangMills.MatterSites.configEntropy_eq_active`).
2. **The gap on all states as the hypothesis**, for any coupling: follows from `LGT.YangMills.MatterSites.IsMassive.isPlanarHamiltonian` and the
   general theorem; not stated separately.
3. **The gap on the gauge-invariant states as the hypothesis**: needs (S), as a named hypothesis or for a class of matter in which it can be proved.

## Fermions

**Status, 2026-12-25: proved in Lean under the condition of a parity element** (`Examples/CompactGroupFermionAreaLaw.lean`): a central `z` with `z² = 1`, `D(z) = -1` that
acts on the fermions of a vertex as their parity, up to a constant sign (`LGT.YangMills.MatterSites.IsFermionic`). For `43264 e N B < Δ₀`, with `Δ₀` a lower bound of the mass
and of `a₀ c`, the Hamiltonian with canonical fermions has a gauge-invariant ground state, unique up to a factor, with a gap of at least `(12/13) Δ₀` on the
gauge-invariant states, and the entropy of the fermions and the links of every set `A` of vertices is at most `C |∂A|`, for every size of the lattice and without a
cutoff. `Examples/SpecialUnitaryFermions.lean` states it for `SU(N)`, `N` even, with the fermions of the library in the defining representation and no other
hypothesis than the bounds of the couplings. `Examples/StaggeredFermionAreaLaw.lean` has masses of either sign, such as staggered ones, by a relabelling of the states of the vertices with a negative mass,
and the Kogut–Susskind couplings in terms of `g`: `exists_hasFermionAreaLaw_specialUnitary` for `SU(N)`, `N` even, `exists_hasFermionAreaLaw_unitary` for `U(N)`, `N ≥ 1`, and
`exists_hasFermionAreaLaw` for a compact matrix group with a link gap and a parity element. Not covered: odd `N` for `SU(N)`; states with static charges; light fermions.

Matter operators at different vertices anticommute, and in two dimensions a Jordan–Wigner ordering makes a hopping term a product
along a string, `ψ†_x U_e ψ_y = ± (local) · ∏_{x < z < y} τ_z`, `τ_z` the fermion parity at `z`. So it is not in the algebra of its sites in
`ManyBody.configNet`. The way around this is to absorb the signs into the links (Zohar and Cirac, arXiv:1805.05347).

### What the library has

`LGT.GaugeSystem.globalConj_fermionicHamiltonian` and its instances: for a central `z` with `z² = 1` and `D(z) = -1`, on any finite lattice whose links
join two different vertices, with untruncated links in the representation basis, for `U(N)`, `SU(2N)`, `SU(2)`. It is an identity of
operators in the algebra **enlarged by auxiliary Majorana modes**, `𝒰 H 𝒰† Ω = H̃ Ω` with `Ω` the vacuum of the modes of type II. `H̃` has the
hopping terms `∓ i t_e ξ_e η†_x U_e η_y`, `ξ_e` a product of the operators `P_ℓ` (left translation by `z`) of links at `x` and `y`, and
`LGT.GaugeSystem.globalConj_fermionicHamiltonian_mul_etaRep_eq` represents the `η` by operators that commute between vertices. The relation between
auxiliary modes and the parity of the matter is in `Reduction/FermionElimination/Statistics.lean`. **What is not there** is one statement on
vectors: a unitary map between the gauge-invariant states of the fermionic theory and those of the commuting one that carries `H` to `H̃`.
That is what the gap and the entropy need.

### A direct transformation without auxiliary modes

**In Lean**: `LGTLean/Gauge/Interlacing.lean` (the sets of links), `LGTLean/Net/PairSign.lean` (the signs) and `LGTLean/Gauge/SignDressing.lean`
(the identities below, for every gauge system with a parity element).

The transformation by `z` at `v` is `𝒢_v = c_v τ_v ∏_{ℓ ∋ v} P_ℓ`, with a sign `c_v = ±1` that depends on the
convention for the charge of the empty vertex (staggered charges). Let `p_ℓ ∈ {0, 1}` be the bit of `P_ℓ = (-1)^{p_ℓ}`.
Fix an order of the vertices. The **interval** of a link `e` is `I(e) = {l | min e ≤ l < max e}`, the lower end included: the strings of
`ψ†_x` and `ψ_y` multiply to `∏_{l ∈ I(e)} τ_l`. (An earlier version of this note had the vertices strictly between the ends. That is right for one fermion mode
at a vertex only, where `ψ† τ = ± ψ†`; the enumeration mentioned there had one mode at a vertex.) A link **crosses** `I(e)` if exactly one end lies in it. Let `M(e, e') = 1`
if `e'` crosses `I(e)` and has no common vertex with `e`, and `0` otherwise.

* **(F1)** `M` is symmetric: two links without a common vertex interlace or do not (`LGT.Lattice.mem_interlaced_comm`).
* So `q(p) = Σ_{{e, e'}} M(e, e') p_e p_{e'}` is defined, and `W = (-1)^{q(p)}` is an involution, a function of the gauge field. It commutes with
  the gauge transformations, the electric energies and the matter operators.
* `W (ψ†_x U_e ψ_y) W = ± (ψ†_x U_e ψ_y)_loc ξ_e · 𝒢(I(e))`, where `loc` means without strings, `ξ_e` is the product of the
  `P_{e'}` over the links `e'` that touch `e` (`e` included) and cross `I(e)`, and `𝒢(I)` is the gauge transformation by `z` at the vertices in `I`. This is an identity of
  operators, not only on gauge-invariant states (`exists_interlacingSign_mul_fermionHopping`).
* **(F2)** `W tr U_p W = ± tr U_p ξ_p`, with `ξ_p` a product of `P_{e'}` over links that touch `p`: a closed path that does not touch `e'` crosses `I(e')` an even number of
  times (`exists_interlacingSign_mul_wilsonLoop`, `Path.exists_touches_of_mem_interlaced`).

So on the gauge-invariant states `W H W = H̃`, a Hamiltonian with matter that commutes between vertices. No auxiliary mode is needed, and `W` is one explicit
sign function.

### The terms and the gap

`P_ℓ` is a unitary function of the representation on `ℓ`: a contraction that raises no height and acts on one site. So `ξ_e (ψ†_x U_e ψ_y)_loc` is a
sum of `N²` products, has norm at most `N`, raises heights by at most one, and acts on at most 9 sites (2 vertices, `e`, at most 6 more links).
The term of a plaquette acts on at most 12 links and is a sum of `N^5` products as before. **In Lean**: `isSiteTerm_dressedLoop`, `isSiteTerm_dressedHopping`
(`Models/YangMills/FermionSites.lean`), and the numbers in `Examples/SquareLinkNeighbours.lean`; at a link there are at most 13 terms.

The theorem on the gap and the area law is stated for any terms that act on at most `k` sites close to each other, at most `d` at a site
(`LGT.YangMills.IsLinkBasis.exists_groundState_closeTerms`): the condition is `4 e 2^{k/2} d (k + 1) N B < Δ₀` and the gap `k/(k+1) Δ₀`. Commuting matter is the case
`k = d = 4`, fermions are `k = 12`, `d = 13`. The constant is poor and can be improved, since the signs are diagonal.
It gives a gap of `H̃` on **all** states of the commuting theory, with a ground state `Ω̃`, and `Ψ = W Ω̃` is the ground state of `H` **among the gauge-invariant states**
(`exists_dressed_groundState`, `LGT.FluxTail.IsGappedGroundState.transform`). Nothing
follows in this way for the fermionic Hamiltonian on states with static charges; for these the gap is
`LGT.GaugeSystem.KogutSusskind.IsWeak.add_gap_le_of_mem_minMaxBoundsOn`. The mass has to have one lowest state at every vertex.

The proof uses a basis of the states of a link that diagonalizes the electric energy and `P`. It exists (`LGT.YangMills.exists_isLinkBasis_parity`).

### The entropy of a region with fermions

**This is the point where a claim can be too strong.** The definition used here: for a set `A` of vertices let `𝔄(A)` be the algebra generated by the
operators `ψ_v`, `ψ†_v` at `v ∈ A` and all operators of the links that begin in `A`. `S_f(A)` is the von Neumann entropy of the state restricted to `𝔄(A)`. If the
Jordan–Wigner order has the vertices of `A` before all others, `𝔄(A)` is the algebra of the first tensor factor, and `S_f(A)` is the entropy of the
coefficient matrix of the vector in this order. It is the entropy of the full
algebra of `A`, with operators that are odd or not gauge invariant included, as in the theorem for commuting matter, not the entropy of the gauge-invariant operators.

**In Lean** (`Models/YangMills/FermionEntropy.lean`) `fermionEntropy` is defined for a vector in any order `r`: the entropy of the sites of `A` in `R Ψ`, with the sign `R` of the
change to an order in which `A` comes first.

* `R` conjugates the fermion operators, and the Hamiltonian, of one order to those of the other (`LGT.GaugeSystem.reorderSign_mul_string`, `reorderSign_mul_fermionHopping`).
* The entropy does not depend on the new order, as long as `A` comes first (`fermionEntropy_eq`).
* In such an order `ψ_v`, `ψ†_v` for `v ∈ A` act on the sites of `A` only (`isBoundedLocal_string`). So `R 𝔄(A) R` is contained in the algebra of the sites of `A`.
* It is all of it, if the fermion operators of a vertex generate all operators of the vertex, as in the Fock space (`fermionAlgebra_eq_region`, `Models/YangMills/FermionAlgebra.lean`). Here
  `𝔄(A)` is the double commutant of the fermion operators with the strings of any order `r`, of the operators of the links, and of the operators on the idle factors. So
  **`fermionEntropy` is the entropy of the state on `𝔄(A)`** (`algebraEntropy_fermionAlgebra`), in the sense of `ManyBody.algebraEntropy`: the infimum of the Shannon entropies
  of the measurements by minimal projections of the algebra. `HasFermionAreaLaw` is stated with it.

For the proof use an order in which `A` comes first. Then `W`, `H̃` and `Ω̃` depend on `A` as well. The ground states for two orders are related by `R`, since each is unique. The constant of the area law does not, since it depends on the bounds of the
Hamiltonian only.

* **(F3)** `M(e, e') = 0` if both ends of `e` lie in `A` and both ends of `e'` outside (`LGT.Lattice.notMem_interlaced`, in Lean).

Let `J` be the links from `A` to its complement and `K` those from the complement to `A`. By (F3), `q` is a sum of a function of the
parities of the links in `A`, in `J` and in `K`, and a function of those outside `A`, in `K` and in `J`. (The links in `J` begin in `A` and belong to its side.) So `W` is a product of two unitaries: one acts on `A`, controlled by `|K|` bits
outside, the other acts outside, controlled by `|J|` bits in `A`. A unitary on one side that is controlled by `r` bits of the other side changes the entropy by at
most `r log 2`: with `ρ_b` the states of `A` for the values `b` of the bits, with probabilities `w_b`, both entropies lie between `Σ w_b S(ρ_b)` and
`Σ w_b S(ρ_b) + r log 2`. The bits outside are traced out, which gives the lower bound of the new entropy. As a statement in `[0, ∞]`:

`S_f(A) ≤ S_{Ω̃}(A) + (|J| + |K|) log 2 = S_{Ω̃}(A) + |∂A| log 2`

(`LGT.SiteEntropy.entanglementEntropy_controlled_le`, `LGT.YangMills.MatterSites.configEntropy_signL2_le`),
and `S_f(A) ≤ (C + log 2) |∂A|`. Here `|∂A|` counts the links between `A` and its complement.

### Tensor networks for the fermionic state

**Status: a paper argument, unrefereed, not in Lean. The sign statement (T) was also checked by a computer enumeration on lattices of up to 4 × 3 vertices with random orders and
random configurations.**

*What the theorem for commuting matter gives.* `LGT.LocalCutoff.exists_hasNearbySitePEPS` is stated for planar Hamiltonians with product terms, so it should apply to `H̃` and approximate `Ω̃` by a
projected entangled pair state. This application has not been written down in Lean. It is a statement on `Ω̃`, **not on `Ψ = W Ω̃`**: `W` couples links that are far apart, so that `Ψ` is not in this way a
projected entangled pair state of the ordered (Jordan–Wigner) tensor product.

*What it should give for `Ψ`: a fermionic projected entangled pair state.* Let every bond carry the bit `p_e` of its link, and put a virtual fermion mode at both ends of the
link `e`, occupied if `p_e = 1`. Let `c_v = 1` for all `v`, so that in a gauge-invariant state the fermion number at `v` is `Σ_{e ∋ v} p_e` mod 2. Then the tensors of a gauge-invariant network are even, and
they define commuting operators with the physical and the virtual modes. Contract the virtual modes of every link.

* **(T)** The sign of this contraction, relative to the ordered physical modes, is `W = (-1)^{q(p)}` times signs that are functions of the parities at one vertex.

*Argument.* Moving the physical modes to the front gives `(-1)^{K(K-1)/2}`, `K` the number of the vertices with an odd fermion number. `K` is even, since every link has two ends, so this is `(-1)^{K/2} = Π_v i^{n_v}`, with
`n_v ∈ {0, 1}` the parity at `v`. Pairing the virtual modes gives a sign `-1` for every two occupied links that cross as chords in the order of the vertices. For links without a common vertex this is interlacing, the form `M` above. For links
with a common vertex, and for the orientation of a link, it is a function of the parities at that vertex or on that link.

The signs at a vertex can be absorbed in its tensor. So a gauge-invariant network for `Ω̃` of bond dimension `D` gives a fermionic network for `Ψ`, with bond dimension at most `2 D`: the factor 2 is needed if the bond does not show
`p_e` at both ends. `W` is unitary, so the error is the same. Unlike `W`, the fermionic network does not refer to an order of the vertices.

*What is open here:* the signs `c_v = -1`, which occur for `U(N)` with odd `N` and a negative mass and make the tensor of such a vertex odd; a definition of fermionic networks in Lean that contains this case and the
statement (T); the application of the approximation theorem to `H̃`.

### Odd `N`: open

For `SU(3)` no element of the group acts as the fermion parity: `D(z) = -1` has determinant `-1`. The parity of a vertex is then not a function of the
links around it. A gauge-invariant state can have three quarks, an odd number, at one vertex and no flux on its links, so the string `∏ τ_z` cannot be
written with link operators, and `W` does not exist. The `ℤ₂` extension of the same source (`LGTLean/Gauge/Z2Extension.lean`,
`Reduction/FermionElimination/Z2Equivalence.lean`) adds a qubit to every link, for every group. **It does not fit the weak-coupling theorem as it stands**: the
qubits have no energy of their own, so the lowest state of a link is degenerate, and the constraint of no `ℤ₂` flux selects a superposition of all loop patterns, not a
product state. One would need the stability of the gap of that commuting Hamiltonian, or an argument that uses the equivalence with the
fermionic theory. The gap on all states is known for `SU(3)` by the theorem with the exchange factor quoted above; the area law is open in this plan.
