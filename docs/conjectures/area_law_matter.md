# The area law with matter: plan and first obstacle

**Status, 2026-12-25: step 1 of the order below is proved in Lean**, for matter that commutes between vertices:
`LGT.YangMills.IsLinkBasis.exists_groundState_matter` (`Examples/CompactGroupMatter.lean`). For a compact matrix group with a gap `c > 0` of the
electric energy of a link, `320 e N B < Δ₀ ≤ a₀ c` and a mass of at least `Δ₀`, the Hamiltonian with plaquettes and hopping terms has a ground
state with a gap of at least `(4/5) Δ₀` on all states. It is gauge invariant, and its entropy on the sites in `A` is at most `C |∂A|`, for
every size of the lattice and without a cutoff. No gap and no penalty is assumed. An example are hard-core bosons in the representation of the group
(`isMassive_hardCore`). **The same with fermions is proved in Lean if the fermion parity is a gauge transformation**, for example for `SU(N)` with `N` even, with the gap
on the gauge-invariant states: `LGT.YangMills.IsLinkBasis.exists_groundState_fermions` and `LGT.YangMills.exists_fermionEntropy_le_specialUnitary`, see the section on fermions.
**For every `N`, `SU(3)` included, the gap on all states and the area law with heavy fermions are proved in Lean on every finite lattice, in any dimension of space**, by an expansion: `LGT.YangMills.IsLinkBasis.exists_groundVector_fermions`, see the last section. Everything else in this file is a plan; nothing is proved in Lean unless a declaration is named.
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
`exists_hasFermionAreaLaw` for a compact matrix group with a link gap and a parity element. Not covered by this theorem: odd `N` for `SU(N)`, for which see the last section; states with static charges; light fermions.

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

**Fermions of any mass at any coupling**, from a gap on the gauge-invariant states and a bound of the electric energy of every link: `physical_gap.md`, section "Fermions".

**Status: proved in Lean**, for the same Hamiltonians and under the same condition `43264 e N B < Δ₀` as the area law, without a hypothesis on the gap
(`LGT.YangMills.IsLinkBasis.exists_groundState_hasFermionicPEPS`; for `SU(N)` with `N` even, for `U(N)`, and for masses of either sign
`LGT.YangMills.exists_hasFermionicPEPS_specialUnitary`, `exists_hasFermionicPEPS_unitary`).

*Step 1, a network for `Ω̃`.* `H̃` is a planar Hamiltonian with product terms, so the theorem for commuting matter applies. `Ω̃` is within `3/(2 (L + 1))` of a gauge-invariant
vector that is a projected entangled pair state with bond dimensions at most `A (L + 1)^w` (`exists_dressed_hasGaussPEPS`; for any close terms
`exists_hasGaussPEPS_closeTerms`). This is a statement on `Ω̃`, **not on `Ψ = W Ω̃`**: `W` couples links that are far apart, so that `Ψ` is not in this way a
projected entangled pair state of the ordered (Jordan–Wigner) tensor product.

*Definition of a fermionic network.* It is the one the library had, `LGT.FermionicPEPS`, after Zohar and Cirac, with the trivial group (`FermionicNetwork`): modes of physical
fermions at the vertices and of virtual fermions at both ends of every link, all on one Fock space; at every vertex an even operator of the modes there; on every link an even operator of its virtual modes. The
operators of the vertices act on the vacuum, then those of the links, and then the virtual modes are projected on their vacuum. Even operators at different places commute, so **no order of
the vertices enters**. From a tensor of numbers `C_x(S, B)` that vanishes for an odd number of occupied modes one gets such a network (`ofTensors`), with the pairing
`Σ_A (∏_A c†_out ∏_A c†_in)†` on the links.

*Step 2, the sign (T).* Let `p_e` be the parity of the virtual modes of the link `e`, and create the physical modes in the order of the vertices
(`occupiedState`; these states are orthonormal, and the operators of the fermions act on them with the Jordan–Wigner strings: `fockInner_occupiedState`, `cdag_occupiedState`, `c_occupiedState`).

* **(T)** The sign of the contraction is `W = ∏ (-1)^{p_e p_f}`, over the interlaced pairs of links, times a function of the parities at each single vertex (`LGT.Lattice.paritySign_reorderParity_eq`,
  `LGT.FermionicPEPS.projectedState_ofTensors`), on every finite lattice and for every order of its vertices.

*Proof.* Two products of homogeneous elements in different orders differ by `(-1)^{Σ π_i π_j}`, over the pairs in the opposite order (`LGT.prod_eq_paritySign_smul`). One product runs over the vertices, with the physical fermion of parity
`n_v = Σ_{e ∋ v} p_e` first and then the ends of links at `v`. The other has all physical fermions first, in the order of the vertices, and then the pairs of ends of each link. The exponent is a quadratic form in `p`
(`reorderParity_eq_sum`). Take two links `e`, `f` without a common vertex. An end of `e` and an end of `f` are moved past the physical fermion which the other carries in one of the two orders, for each of the four pairs of ends: this is even. The ends of the links are moved past each other
for each end of `f` that comes before an end of `e`: this is odd if and only if the links interlace (`orderCount_add_orderCount`). All other coefficients belong to one link or to two links with a common vertex.

*Step 3, from a network with parities to a fermionic one* (`projectedState_fermionize`). In a gauge-invariant state the number of occupied modes at `v` is `Σ_{e ∋ v} p_e` mod 2 (`IsFermionic.mul_prod_crossing_eq_one`). The virtual modes at an end of a link carry the state of the bond and the parity
`p_e` of the link: the states of the bond are embedded in the sets of modes with an even and with an odd number of elements. The tensors are then even, and the local signs are absorbed. The tensor of a vertex depends on the states of its outgoing links only, and the pairing does not depend on the gauge field
(`exists_fermionicNetwork`). The dimension of the bond space, the Fock space of the virtual modes at one end, is at most `4 D`. `W` is unitary and commutes with the gauge transformations, so the error is the same and the vector of the fermionic network is gauge invariant (`HasGaussPEPS.fermionic`).

*The signs `c_v = -1`.* For `U(N)` with odd `N` and a negative mass `z` acts at the vertex as `-(-1)^{ψ†ψ}`. The number of **holes** then has the parity `Σ_{e ∋ v} p_e` (`holeParity_eq`). So the fermion modes of the network are the particles at the
vertices with `m_v ≥ 0` and the holes at those with `m_v < 0`.

**The operators of the Hamiltonian in these modes** (`States/PEPS/Fermionic/YangMillsModes.lean`): let `J` send a configuration to the same configuration of the gauge field, tensored with
the state in which the modes are created in the order of the vertices. `J` is injective, it carries the operators of the gauge field to themselves (`modeMap_link`), and it carries `ψ_{v,a}` with its Jordan–Wigner string to the annihilation operator
of the particle or the creation operator of the hole `(v, a)`, up to a constant sign for each mode (`modeMap_jwAnnihilation`, `modeMap_jwCreation`, `isModeSite_hole`). So the hopping terms are `Σ_{ij} W(p)_{ij} ⊗ Ψ†_{x,i} Ψ_{y,j}`, without strings
(`modeMap_fermionHopping_hole`). For a hole the sign depends on the colour `a` as well as on the vertex: it is `(-1)^{#{b < a}}` times the product of `c_w` over the vertices `w` before `v`.

*What is not claimed.* The exponent `w` is very large. The tensors are even, but they are not shown to be symmetric under a group action on the bonds; for commuting matter see `LGT.PEPS.exists_isSymmetric_of_gaugeOp_eq`. The bounds are uniform in the size of the lattice at fixed
couplings, and nothing is said about a continuum limit.

### Every `N`, by the exchange factor

For `SU(3)` no element of the group acts as the fermion parity: `D(z) = -1` has determinant `-1`. The parity of a vertex is then not a function of the
links around it. A gauge-invariant state can have three quarks, an odd number, at one vertex and no flux on its links, so the string `∏ τ_z` cannot be
written with link operators, and `W` does not exist. The `ℤ₂` extension of the same source (`LGTLean/Gauge/Z2Extension.lean`,
`Reduction/FermionElimination/Z2Equivalence.lean`) adds a qubit to every link, for every group. It does not fit the weak-coupling theorem as it stands: the
qubits have no energy of their own, so the lowest state of a link is degenerate. For the theorem from a gap on the gauge-invariant states, at any coupling and any mass, this is no obstacle, and there the extension
is used: `LGT.YangMills.exists_lightFermions_areaLaw_openSquare`, `physical_gap.md`.

**The strings need not be absorbed. The gap and the area law are proved in Lean for every compact matrix group with a gap `c` of the electric energy of a link, `SU(3)` included, on every
finite lattice whose plaquettes have four different links** (`LGT.YangMills.IsLinkBasis.exists_groundVector_fermions`, `LGTLean/Examples/CompactGroupFermionExpansion.lean`). Let at most `d` plaquettes and
hopping terms involve a given link or vertex, `Δ ≤ a_e c`, the energy of a vertex have one lowest state, gauge invariant, with the others at least `Δ` above it, and `|β_p|, |t_e| ≤ B`. If

`640 e d² N² B ≤ Δ`,

there is a normalized gauge-invariant ground vector, unique up to a factor, with the gap `(4/5) Δ` **on all states**, with or without static charges, and `S(A) ≤ |∂A|/(8 d)` for every set `A` of vertices. The entropy is that
of the von Neumann algebra of the fermions at the vertices of `A` and the links that begin there, for the strings of any order of the vertices. `∂A` is the set of the links and vertices of
the region in a common term with one outside. For `SU(N)`, every `N ≥ 2`, with masses of either sign, `|m_v| ≥ M₀`, `|t_e| ≤ t₀` and the Kogut–Susskind couplings on the open and the periodic hypercubic lattice of
dimension `D ≥ 2`, the condition is `2560 e D² N² max(1/(2g²), t₀) ≤ min(M₀, (g²/2) C_F)`, with `d = 2D` (`exists_groundVector_fermions_hypercubic_specialUnitary`).

*Proof.* It is the expansion of `area_law_expansion_nonabelian.md` with the exchange factor `σ` of the fermions.

1. **Locality.** The parity of a state of a vertex is counted from its lowest state, so with a negative mass it counts the holes. The hopping terms with their strings commute with the creation of even excitations elsewhere, and
   are local for `σ` (`Models/YangMills/FermionLocality.lean`). The dressing `T` is even (`Reduction/ProductVacuum/ExchangeDressing.lean`).
2. **The cut.** Let the vertices of `A` come first. For configurations `x`, `y` without a common excited site `σ(x, y) = σ_A(x_A, y_A) σ_B(x_B, y_B) (-1)^{p(x_B) p(y_A)}`. If `x` is even, `p(x_B) = p(x_A)`, and `σ_A(x_A, y_A) (-1)^{p(x_A) p(y_A)}` is
   the exchange factor of the opposite order on `A`. So `σ` is a product of factors of the two sides (`factorsAlong_fermionic`, `Reduction/ProductVacuum/FermionicCut.lean`), and `‖a†(T) f‖₁ ≤ ‖T‖₁ ‖f‖₁` holds in the trace norm across the cut
   for even `T`. No splitting of `T` by the parities of its two parts is needed.
3. **The terms.** A string is a product of signs of single vertices, so a hopping term is a sum of `N²` products of two contractions, one for each side of the cut. Its norm in the trace norm of the blocks is at most `4 N² |t|`, as for a plaquette
   (`Reduction/CutProducts.lean`, `Models/YangMills/FermionCut.lean`). The number of states of a link does not enter.
4. **No cutoff, any order.** The ground vectors between finitely many states of the links converge, and the bound of the Schmidt coefficients passes to the limit (`Reduction/WeakCouplingGroundState.lean`). The ground vectors for two orders are related by the sign of the reordering, since they are unique.

*What is not claimed.* The condition is one of strong coupling and heavy fermions at a fixed lattice spacing, sufficient and not sharp. Nothing is said here about light fermions, for which the gap is a hypothesis (`physical_gap.md`), or about a continuum limit. The approximation by projected entangled pair states above is proved
only if a central element acts as the parity; for every `N`, at strong coupling with heavy fermions, the expansion gives a fermionic network (`LGT.YangMills.exists_groundVector_fermionicNetwork_specialUnitary`, `peps_from_expansion.md`). Two short web searches (2026-12-25) found no area law for a lattice gauge theory with fermions in more than one dimension of space at strong coupling; this is no evidence that there is none.
The mechanism, an expansion about a product state, is standard.
