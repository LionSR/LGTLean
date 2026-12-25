# The area law with matter: plan and first obstacle

**Status, 2026-12-25: step 1 of the order below is proved in Lean**, for matter that commutes between vertices:
`LGT.YangMills.IsLinkBasis.exists_groundState_matter` (`Examples/CompactGroupMatter.lean`). For a compact matrix group with a gap `c > 0` of the
electric energy of a link, `320 e N B < Δ₀ ≤ a₀ c` and a mass of at least `Δ₀`, the Hamiltonian with plaquettes and hopping terms has a ground
state with a gap of at least `(4/5) Δ₀` on all states. It is gauge invariant, and its entropy on the sites in `A` is at most `C |∂A|`, for
every size of the lattice and without a cutoff. No gap and no penalty is assumed. An example are hard-core bosons in the representation of the group
(`isMassive_hardCore`). Everything else in this file is a plan; nothing is proved in Lean unless a declaration is named.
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
and grows with it. This has not been worked out.

## Proposed order

1. **Strong coupling with massive matter, without penalty and without (S).** If `m_v` has one lowest state, invariant under the group, with a gap, and `t` and `β`
   are small compared with the gaps of `a E²` and `m`, the gap holds on **all** states for min–max values on the algebraic states:
   `LGT.GaugeSystem.KogutSusskind.IsWeak.add_gap_le_of_mem_minMaxBoundsOn` (`Reduction/ProductVacuum/DynamicalMatter.lean`), used for
   Yang–Mills in `Models/YangMills/DynamicalMatter.lean`, with fermions. For commuting matter **done**, with the ground vector in `ℓ²`: the gap from
   `LGT.LocalCutoff.exists_isGappedGroundState_of_isWeakCoupling_symm`, a statement on local terms on any set of states of a site
   (`Reduction/WeakCouplingGroundState.lean`, `Reduction/GroundStateSymmetry.lean`), and the terms from `Models/YangMills/MatterSites.lean`.
   *Labels of the sites:* `κ × m` for all sites, with idle factors, whose on-site energy is at least the gap off one state. The ground state
   vanishes where an idle factor is in another state, so the entropies are those of the theory without idle factors
   (this last step is a remark, not a statement in Lean).
2. **The gap on all states as the hypothesis**, for any coupling: follows from `LGT.YangMills.MatterSites.IsMassive.isPlanarHamiltonian` and the
   general theorem; not stated separately.
3. **The gap on the gauge-invariant states as the hypothesis**: needs (S), as a named hypothesis or for a class of matter in which it can be proved.

**Fermions.** Matter operators at different vertices anticommute, so a hopping term is not in the algebra of its sites in
`ManyBody.configNet`; in two dimensions a Jordan–Wigner ordering makes it a product along a string. This enters in the locality of the terms, in
the products over sites (`HasSiteProducts`) and in the entropies of regions. The gap of step 1 is proved with fermions, by
an exchange factor. The area-law part would need a net of fermionic algebras.
