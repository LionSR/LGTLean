# Claims of the literature that are settled here

Statements that a paper conjectures, argues for or takes as plausible, and that a theorem of the
library proves or refutes. The exact statements with their sources, the hypotheses and what stays
open are in the register [`docs/conjectures/README.md`](../conjectures/README.md).

* The average of the staggered determinants over the `ℤ₃` rotations of all temporal links is
  positive on every lattice (arXiv:1508.03522). **False** on the `4 × 2 × 2` lattice at `m = 0`,
  `e^μ = 3/2`, on a nonempty open set of configurations:
  `LGT.CenterSubsets.not_centerSubsetPositivity`,
  `LGT.CenterSubsets.isOpen_nonempty_subsetWeight_neg`.
* Pseudogenerators with a noncompliant sequence protect a `ℤ₂` gauge theory from generic initial
  states (arXiv:2108.02203). **False** for the sequence of the source and every `L ≥ 3`, for an
  initial state in the target sector with any even number `2 ≤ N < L` of bosons, at times of the
  order `V`, if the parameters of the error satisfy explicit inequations:
  `LGT.Z2Pseudogenerator.exists_le_violation`.
* Staircase prethermalization "regardless of what initial state" (arXiv:2004.07254). The sentence
  **fails** for `L = 4` at times of the order `1/λ`, if two explicit frequencies differ:
  `LGT.Z2Staircase.exists_one_add_le_violation`.
* The linearization identity of two-dimensional gauge theory does not hold for `S⁷` or `S²`
  (arXiv:2012.02591). `S⁷`: **proved**,
  `LGT.Euclidean.OrientedTriangulation.octonion_linearization_fails`; `S²`: depends on the reading,
  see the register.
* The `SU(2)_k` Kogut–Susskind models converge to the `SU(2)` model as `k → ∞` (arXiv:2304.02527).
  **Proved** for every level on every finite trivalent lattice, `g ≠ 0`:
  `LGT.QDeformed.SpinNetworkLattice.tendsto_minMaxValue_qHamiltonian`.
* The levels of `ℤ_N` gauge theories converge to those of `U(1)` (arXiv:1503.04340,
  arXiv:1705.11047). **Proved** for the pure theory on a fixed finite lattice, every level with the
  error `O(1/N²)`, `g ≠ 0`: `LGT.ZNLimit.isBigO_minMaxValue_hamiltonianZN_gauss_sub`; without a rate
  in the form of the source, on a lattice with a closed loop:
  `LGT.Digitization.tendsto_gridLevel`.
* The one-loop splitting of the torelon polarizations is positive for all `N ≥ 2`
  (arXiv:2612.00849). **Proved** from the one-loop formula of the source:
  `LGT.Torelon.splitting_pos`.
* Pure Yang–Mills theory in the dual representation of the strong coupling expansion "is sign
  problem free after contracting the tensor network" (arXiv:1811.02817, arXiv:1911.08389). **False**
  for `d ≥ 4`, every `N ≥ 2` and extent `L ≥ 3`: a nonorientable surface of 34 plaquettes has the
  weight `-N^{-33}`, `LGT.DualWeights.weight_occupation`, `LGT.DualWeights.not_weight_nonneg`; for
  `SU(2)` a single term is negative from `d = 3` on,
  `LGT.DualWeights.exists_resolvedWeight_neg_three`.
* `SU(2)` quantum link models recover the Kogut–Susskind theory for large representations
  (arXiv:2602.23213). **Depends on the family**: proved for the symmetric family, for every level on
  a fixed finite lattice, with an error `O(1/n²)` whose constant grows with the lattice,
  `LGT.QuantumLinkSU2.abs_symmetricLevel_sub_le`; false for every family of irreducible
  representations with `L² ≠ R²`,
  `LGT.QuantumLinkSU2.not_forall_tendsto_groundEnergy_of_isAsymmetric`.
* Stark gauge protection stabilizes the local symmetry for all accessible times (arXiv:2203.01338).
  The local symmetry is **not conserved** at times of the order `V` in the cases proved, see the
  register: `LGT.Z2Stark.exists_le_leaving_domainWall`, `LGT.Z2Stark.exists_le_leaving_twoBosons`.
  On the open chain the bounded weights `1, -2, 3` protect every state of the target sector, with a
  violation of at most `C (1/V + |t|/V²)²`:
  `LGT.Z2Pseudogenerator.exists_violation_le_periodicWeight`.
* All cells whose inner sites form a polygon have the local independence property for valence bond
  states (arXiv:1101.1621). **Proved** for every `n ≥ 3`:
  `ManyBody.PolygonCell.iSupIndep_cellSpace`.
* Three finite winding sums for the quark number density of one-dimensional QCD agree for all `μ`
  (arXiv:1307.1416). **Proved** for every number of flavours and every `SU(N)`, in the eigenvalue
  representation: `LGT.Euclidean.WindingSums.sums_identical`.
* The number of linearly independent coverings of the checkerboard lattice by singlets, one on every
  crossed plaquette, equals the number of six-vertex configurations (arXiv:2607.15813). **Not equal,
  and the number is found**: on the `a × b` torus, `a, b ≥ 2`, it is smaller by `ab + 2`:
  `ManyBody.EulerianState.finrank_span_ket_torus_add_eq`.
* The simplicial chiral models with `d` matrices have the critical coupling `β_c = 1/d` at large `N`
  (arXiv:hep-th/9508015). **Proved** for the effective action of the source, for all real `d > 0`:
  `LGT.OneLink.IsMinimizer.isWeak`, `isStrong`; assumed as in the source: the large-`N` form of the
  one-link integral and the evaluation at the minimum.
* Two-flavour QCD at strong coupling in continuous time has no sign problem at nonzero baryon
  chemical potential (arXiv:2212.11328, arXiv:2112.11875). **False** at nonzero baryon number, in a
  model of the site states that is derived from the action on paper:
  `LGT.StrongCoupling.weight_exchanges`; summed over the baryon numbers of two sites a weight is
  negative for `10/9 ≤ e^{μ_B/T} ≤ 39`: `LGT.StrongCoupling.summedWeight_neg`. For three flavours a
  negative weight occurs without baryons: `LGT.StrongCoupling.strangeWeight_exchanges`.
* Qubit embedding algebras of all antisymmetric representations of `SU(N)`: `SU(binom(2N,N) − 1)`
  (arXiv:2112.02090). **True for odd `N ≥ 3`, false for even `N`**, where the algebra is orthogonal:
  `LGT.QubitEmbedding.nonempty_embeddingAlgebra_equiv_sl`,
  `LGT.QubitEmbedding.nonempty_embeddingAlgebra_equiv_so_minorSpace`.
* All configurations of the pair-flip model on the square lattice with a dimer are connected
  (arXiv:2108.10324). **Proved** on `a × b` rectangles, `a, b ≥ 2`, for each value of the conserved
  charges: `LGT.PairFlip.rectangle_reachable_iff`.
* The frozen sites of the particle-conserving East model vanish for `n > 1/2` and appear
  continuously below, with exponent one (arXiv:2307.01993). **Proved**, with the exact fraction
  `max(0, 1 − ((r+1) n)²)` for the range `r`: `LGT.EastModel.tendsto_frozenFraction`.
* Scalar QCD at strong coupling has positive weights for more than three flavours when every flavour
  current is conserved (arXiv:1710.08243). **False** for every number of flavours from four on if
  the flavours are fixed on every link: `LGT.ScalarBaryons.resolvedWeight_ring_neg`; open for the
  weights summed over the flavours.
* The mirror fermion determinant of a two-dimensional Yukawa–Higgs model has no sign problem for
  `h > 1` ("we have no analytic proof") (arXiv:hep-lat/0701004). **Proved** for every `h ≥ 1` and
  every Higgs field: `LGT.MirrorFermion.exists_det_mirrorMatrix_eq_ofReal`.
* The character expansion of the Itzykson–Zuber pair correlator, proposed from known cases
  (arXiv:2611.34829). **Proved** for every `N`, with one index corrected:
  `LGT.OneLink.hasSum_pairTerm`. A proof was claimed in a preprint that has been removed.
* The flavour symmetries generated by the Onsager charges of Hamiltonian staggered fermions are
  `U(2^n)` for `d = 2n` and `U(2^n) × U(2^n)` for `d = 2n + 1`, "a conjecture, extrapolated" from
  `d ≤ 4` (arXiv:2612.10180). **Proved** for every `d`, as Lie algebras, on the zero modes and for
  the reading of the charges in the register: `LGT.StaggeredOnsager.numberFlavor_even`,
  `LGT.StaggeredOnsager.numberFlavor_odd`.
* The dynamical Lie algebra of the hopping and mass terms of the `ℤ₂` theory on a ring is `su(2)^ν`,
  `ν` growing by one for every four sites (numerics for `N ≤ 12`) (arXiv:2606.05719). **Proved** for
  every even `N ≥ 4` with `ν = ⌈N/4⌉`: `LGT.Z2Ring.nonempty_equiv`, `LGT.Z2Ring.finrank_cyclicLie`.
* Number-conserving real hopping rotations `σ⁺_i σ⁻_j − h.c.` on a ring with one NNN bond generate
  `so(D_{N,k})`, and graph dependence of the simultaneous hopping Lie algebra (arXiv:2610.07173,
  arXiv:2309.15547). **Proved and classified** for every connected simple graph on `n ≥ 4` sites:
  full simultaneous real skew control iff an odd cycle and a vertex of degree `≥ 3`, with exact
  path, cycle, and bipartite middle-weight blocks: `ManyBody.lieSpan_ring`,
  `ManyBody.Hopping.full_iff`, `ManyBody.Hopping.classification`;
  [`hopping_classification.md`](../notes/hopping_classification.md).
