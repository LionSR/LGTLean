# The entanglement area law of gauge theories in two space dimensions

Record of 2026-12-25.

## The claim

The most precise statement found is in Abrahamsen, Tong, Bao, Su and Wiebe,
arXiv:2203.16012v2, `TEXT_main.tex`, line 6:

> It has long been conjectured that for a wide range of quantum systems
> described by gapped local Hamiltonians, the entanglement entropy with respect
> to any bipartition of the system scales as the boundary area.

and, line 14, "The entanglement area law is a prerequisite for the ground state
to be efficiently approximable by a tensor network state". They prove it in one
space dimension, with infinite-dimensional links. Lines 18–24 name the
difficulty: the known bounds depend on the dimension of the local space.
Jha, Taher, Bakalov and Kemper, arXiv:2612.04479v1, `v1.tex`, line 119, for a
gauge theory in three space dimensions: "the entanglement of a gapped ground
state across a plane is conjectured to obey an area law".

The survey *Yang–Mills for probabilists* of Chatterjee was suggested as a source;
its area law is Wilson's, for loops, and not a statement about entanglement.

**Novelty.** Searches of 2026-12-25 found no proof in two space dimensions for
gauge theories. The search was not exhaustive. Close results: Michalakis,
arXiv:1206.6900v2, Theorem `thm:area-law`, transports an area law along a path
of gapped Hamiltonians; strong-coupling expansions of the entropy to a finite order,
known to us from abstracts only; area laws for harmonic lattices. The method
used here, an expansion about a product state, is standard, and an area law for
weakly perturbed product states is not a surprise to experts. What we did not
find stated is a constant that does not depend on the local dimension.

## Proved in Lean

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`. `∂A` is
the set of links of `A` that share a plaquette with a link outside `A`. The
entropy is that of the tensor product of the link spaces. All bounds are for the
Rényi entropy of order 1/2, hence for the von Neumann entropy.

**(a) Area law, no hypothesis on the gap, constant independent of the volume,
of the dimension of space and of the cutoff.**

| Theory | Condition | Bound | Declaration |
|---|---|---|---|
| any weakly perturbed product state | `2 e v d (k+1) ≤ ρ Δ`, `2 ρ k d ≤ 1` | `(4ρ/k) \|∂A\|` | `LGT.ProductVacuum.IsWeakPerturbation.exists_areaLaw` |
| `SU(2)`, spins `≤ N/2`, any lattice | `4 e \|β\| (5/2)^k d (k+1) ≤ ρ (3/8) g²` | `(4ρ/k) \|∂A\|` | `LGT.SU2Lattice.Untruncated.exists_areaLaw` |
| the same, open hypercubic lattice | `ρ = 1/16` in two dimensions | `ρ \|∂A\|` | `LGT.SU2Lattice.Untruncated.exists_areaLaw_hypercubicOpen` |
| compact QED, fluxes `≤ M` | `4 e d (k+1) ≤ ρ g⁴` | `(4ρ/k) \|∂A\|` | `LGT.StrongCoupling.hasAreaLaw_hamiltonianKS` |
| `ℤ_N`, no truncation | `2 e \|β\| d (k+1) ≤ ρ λ (1 - cos(2π/N))` | `(4ρ/k) \|∂A\|` | `LGT.StrongCoupling.hasAreaLaw_hamiltonianZN`, uniformly in `N`: `hasAreaLaw_hamiltonianZN_coupling` |
| compact QED **without a cutoff** | as with the cutoff | `Σ_i s_i ≤ exp((2ρ/k) \|∂A\|)` for the Schmidt coefficients | `LGT.StrongCoupling.cutNorm_groundVector_hamiltonianKS_le`, and for the entropy `eventually_regionEntropy_hamiltonianKS_le` |

The ground state is that of the Hamiltonian on all of the link space. It is
unique there, so no penalty for the Gauss law is needed; that it is gauge
invariant is proved in `exists_isGappedVacuum` and `exists_isConfiningVacuum_*`.

The couplings are strong: on the square lattice compact QED needs
`g⁴ ≥ 640 e`, `g ≥ 6.5`, with the constant `1/16`. No attempt was made to
improve this.

*Proof* (`Reduction/ProductVacuum/CutNorm.lean`, `EntropyBound.lean`). The
ground vector is `e^{a†(T)} |o⟩`, with creation operators of excitations of the
links over the state without flux. Each creation operator is a product of two
contractions, one on each side of the cut, so it does not increase the sum of
the Schmidt coefficients. Split `T` into the parts in `A`, outside `A`, and
across the cut. Without the last part the vector is a product; so
`Σ_i s_i ≤ e^{2τ}`, with `τ` the sum of `|T(x)|` over the excitations across the
cut, and `S ≤ S_{1/2} = 2 log Σ_i s_i ≤ 4τ`. The coefficients `T(x)` are analytic
in the couplings, and vanish across a shell whose couplings are zero; the
Schwarz lemma gives a factor `ρ` for every shell between a link and the cut.
Summing over the layers gives `τ ≤ const |∂A|`. The number of states of a link
does not enter.

**(b) Approximation within `1/L` by PEPS with bond dimension at most `C L^c`**,
for the open `L × L` square lattice, `L ≥ 2`, no hypothesis on the gap:
`LGT.PlanarLinks.exists_peps_hamiltonianKS` (compact QED with fluxes `≤ M`,
`40 e ≤ g⁴`), `exists_peps_hamiltonianZN` (`20 e |β| ≤ λ (1 - cos(2π/N))`),
`exists_peps_SU2` (spins `≤ N/2`, `40 e |β| (5/2)⁴ ≤ (3/8) g²`).
**`C` and `c` depend on the cutoff** and on the couplings.

Every vertex carries its right and its upper link, `q²` states in all; the
links that leave the square carry an electric energy only. A plaquette then has
range two, and TNLean's `rangePolynomialPEPSApproximation` applies without
grouping sites to nearest-neighbour form.

**The conditional theorem, at any coupling.** For Hermitian terms of bounded
norm and range on the same lattice, a unique ground state and a gap `Δ` on the
full link space imply an area law (`LGT.PlanarLinks.exists_areaLaw_of_gapped`)
and the approximation by PEPS (`LGT.PlanarLinks.exists_peps_of_gapped`). The
constants depend on `q`, the range, the norms and `Δ`. These are corollaries of
the theorems on spin systems in TNLean, `uniformAreaLaw` and
`rangePolynomialPEPSApproximation`. A theory with a gap on the gauge-invariant
states only needs a penalty for the Gauss law first; this is not done.

## On paper only

*The PEPS can be taken gauge invariant*, with error `2/L` and bond dimension at
most `q² C L^c`. Let `Φ` be the normalized PEPS, `‖Φ - e^{iθ} Ω‖ ≤ 1/L`, and
`P = ∏_v P_v` the product of the commuting projections onto the Gauss law. As
`P Ω = Ω`, `‖P Φ - e^{iθ} Ω‖ ≤ 1/L`, and normalizing at most doubles the error.
`P_v` acts on the two links of `v` and on one link of each of the vertices to the
left and below. So it is a tensor network operator with bonds from `v` to these
two vertices, of dimension at most `q²`, the dimension of the operators on one
link. Every edge of the lattice is used by one `P_v` only.

## Open

* Gapped gauge theories in two dimensions with infinite-dimensional links at
  couplings where the expansion does not converge. The conditional theorem has a
  constant that depends on the cutoff, so it does not give a bound without one.
* Constants independent of the cutoff in (b). Combining the constants of
  TNLean with a cutoff growing with `L` was not analysed.
* `SU(2)` without a cutoff. The bound does not depend on the cutoff; the passage
  to the limit is done for compact QED only.
* `SU(N)` and `U(N)`. Their gap (`Models/YangMills/`) uses operator norms and the
  Euclidean norm of the coefficients of `T`, which does not bound the sum of
  `|T(x)|` uniformly in the cutoff. Expected: a bound of the column sums of the
  plaquette operator in a suitable basis, or a norm adapted to the cut, repairs
  this. Nonabelian finite groups: likewise not done.
* The torus for (b).
* Entropies of a gauge theory defined by the algebra of gauge-invariant operators
  of a region.
