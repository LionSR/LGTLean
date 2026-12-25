# Gap, area law and tensor networks for untruncated gauge theories in 2+1 dimensions: what is claimed

**Status, 2026-12-25.** The theorems named here are proved in Lean with the axioms `propext`, `Classical.choice`, `Quot.sound` only. Their statements were
read a second time, independently of the proofs, down to the definitions; no error was found. The judgements about novelty rest on short web searches and are not certain.

## The claim

**Given a spectral gap, the ground state of a lattice gauge theory in 2+1 dimensions with a compact gauge group and no cutoff of the links obeys a strict area law, and has gauge-invariant
approximations by projected entangled pair states of polynomial bond dimension.** The gap is a *hypothesis*, for the gauge-invariant states only, and the coupling is arbitrary.

| Statement | Declaration |
|---|---|
| `S(A) ≤ C \|∂A\|`, pure theory of a compact matrix group | `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_physical_gap` |
| the same for planar Hamiltonians with infinitely many states at a site | `LGT.LocalCutoff.exists_configEntropy_le` |
| the same from a gap on the functions invariant under a local symmetry, with every height at most a constant with probability `3/4` as a hypothesis | `LGT.LocalCutoff.exists_configEntropy_le_of_height_le` |
| a compact matrix group with commuting matter at every coupling, from a gap on the gauge-invariant states and a bound of the electric energy of every link with probability `3/4` | `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_matter_of_physical_gap` |
| PEPS, bond dimension `A L^w`, error `3/(2 L)`, gauge invariant | `LGT.YangMills.IsLinkBasis.exists_hasInvariantPEPS_of_physical_gap` |
| the same with a tensor on every vertex and link and every tensor symmetric under the group | `LGT.YangMills.IsLinkBasis.exists_hasSymmetricPEPS_of_physical_gap` |
| the same with finitely many states of commuting matter at a vertex, from a gap on *all* states | `LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_of_gap` |
| **`S(A) ≤ C (a + b)` for every rectangle of the `L × L` torus with commuting matter at every coupling, translation invariant, from a gap on the gauge-invariant states alone**; the matter space of a vertex has a gauge-invariant vector | `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus` |
| PEPS for the same theory from the same two hypotheses, gauge invariant | `LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_of_physical_gap` |
| canonical fermions of any mass in place of the commuting matter, for a group with a parity element, any coupling, from the same two hypotheses | `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_physical_gap`, `exists_hasFermionicPEPS_of_physical_gap`; `SU(N)`, `N` even: `LGT.YangMills.exists_lightFermions_specialUnitary` |
| the area law for canonical fermions of any mass and a group **without** a parity element, `SU(3)` included, any coupling, from the same two hypotheses; the gap is needed only on the gauge-invariant states with the parity of the ground state | `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_sector_gap`; `SU(N)`, every `N ≥ 2`: `LGT.YangMills.exists_lightFermions_areaLaw_specialUnitary_of_sector_gap` |
| fermionic PEPS for the same groups and hypotheses, bond dimension `A (L + 1)^w`, error `3/(L + 1)`, gauge invariant; **only for an even number of fermions** | `LGT.YangMills.IsLinkBasis.exists_hasFermionicPEPS_of_sector_gap`; `SU(N)`, every `N ≥ 2`: `LGT.YangMills.exists_lightFermions_hasFermionicPEPS_specialUnitary` |
| the area law of the row before the last with the gap on all gauge-invariant states; `SU(N)` for every `N ≥ 2`. The square has a corner without links, whose mass `m` then satisfies `Δ ≤ N \|m\|`, see `physical_gap.md` | `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_physical_gap_of_hasSign`, `LGT.YangMills.exists_lightFermions_areaLaw_specialUnitary` |
| **`S ≤ C (a + b)` for every rectangle of the `L × L` torus with canonical fermions of any mass, couplings with a period, a group with a parity element, from a gap on the gauge-invariant states alone** | `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus` |
| **the same for every compact matrix group, without a parity element, `SU(3)` included, from a gap on the gauge-invariant states alone** | `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_isFermionMatter`; `SU(N)`, every `N ≥ 2`: `LGT.YangMills.exists_fermionEntropy_le_torus_specialUnitary` |
| canonical fermions of any mass and every compact matrix group on a finite lattice placed in a region of the plane without holes, from the gap and the bound of the electric energy | `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph` |

**The hypothesis can be met**: at strong coupling the gap is proved, uniformly in the lattice.

| Theory | Condition | Declaration |
|---|---|---|
| `SU(N)`, `N ≥ 2` | `20 N ≤ g⁴ C_F` | `LGT.YangMills.exists_configEntropy_le_specialUnitary`, `exists_hasInvariantPEPS_specialUnitary` |
| compact matrix groups on any finite lattice, in any dimension of space; area law with an explicit constant | `640 e d² N² B ≤ Δ`; for `SU(N)` `2560 e (D-1)² N² ≤ g⁴ C_F` | `LGT.YangMills.IsLinkBasis.exists_groundVector_expansion`, `exists_groundVector_hypercubic_specialUnitary` |
| compact QED | `21 ≤ g⁴` | `LGT.CompactQED.exists_fluxEntropy_le_of_le` |
| compact group with heavy commuting matter | `320 e N B < Δ₀` | `LGT.YangMills.IsLinkBasis.exists_groundState_matter`, `exists_groundState_matter_hasGaussPEPS` |
| compact group with heavy fermions whose parity is a gauge transformation, such as `SU(N)` with `N` even and `U(N)`, masses of either sign; gap on the gauge-invariant states | `43264 e N B < Δ₀` | `LGT.YangMills.IsLinkBasis.exists_groundState_fermions`, `LGT.YangMills.exists_hasFermionAreaLaw_specialUnitary`, `exists_hasFermionAreaLaw_unitary` |
| compact matrix groups with heavy fermions on any finite lattice, in any dimension of space, `SU(3)` included, masses of either sign; gap on all states and area law with an explicit constant | `640 e d² N² B ≤ Δ`; for `SU(N)` `2560 e D² N² max(1/(2g²), t₀) ≤ min(M₀, (g²/2) C_F)` | `LGT.YangMills.IsLinkBasis.exists_groundVector_fermions`, `exists_groundVector_fermions_hypercubic_specialUnitary` |

## What is not the novelty

**The gap at strong coupling is of a known type.** Yarotsky, arXiv:math-ph/0412040, proves a gap uniform in the volume for weak perturbations of classical lattice systems with a simple
gapped product ground state, also with infinitely many states at a site. The Kogut–Susskind Hamiltonian at strong coupling is of this kind. What is ours is the explicit
condition, the open lattice and the formal proof.

**At strong coupling there are simpler ways to the area law.** For compact QED at `g⁴ ≥ 640 e` the library has one, by an expansion and with an explicit constant
(`LGTLean/Examples/StrongCouplingAreaLawUntruncated.lean`). For every compact matrix group on **any finite lattice, in any dimension of space**, it is
`LGT.YangMills.IsLinkBasis.exists_groundVector_expansion` (`LGTLean/Examples/CompactGroupExpansionAreaLaw.lean`), with `S(A) ≤ |∂A|/(8 d)`, `d` the number of plaquettes at a link; for `SU(N)` on the hypercubic
lattice of dimension `D` the condition is `2560 e (D-1)² N² ≤ g⁴ C_F`. The proof is `area_law_expansion_nonabelian.md`: the ground state is `Ω = e^{a†(T)} |o⟩`, and the part of `T` across the cut is small in the trace norm.
It does not use a gap as a hypothesis, and it says nothing beyond strong coupling. The same expansion gives gauge-invariant networks of bond dimension `1 + 2 (K/ε)^w`, `K` the number of links, for every accuracy `ε` and in any dimension (`LGT.YangMills.IsLinkBasis.exists_groundVector_network`, `peps_from_expansion.md`), with an explicit `w → 0` as `g → ∞`, also with symmetric tensors (`LGT.YangMills.exists_groundVector_symmetricNetwork_hypercubic`).

So the theorems at strong coupling show that the hypotheses of the general theorem are not empty. **The weight is on the implication from the gap, at every coupling where there is one.**

**For spins.** For a finite local dimension both implications are those of the manuscripts of OpenAI of September 24, 2026, on the area law and on *Polynomial PEPS approximation of gapped
square-grid ground states*, as formalized in TNLean. The manuscripts are public and, to our knowledge, not peer reviewed. The theorems here do not depend on trust in them, since the proofs are
complete in Lean; their attribution does. New here are the absence of a cutoff of the local spaces, the constants that do not see the on-site terms, and the gauge invariance.

**Along a gapped path.** For spins with a finite local dimension the area law is stable along a path of gapped Hamiltonians: Van Acoleyen, Mariën and Verstraete, arXiv:1304.5931, and Mariën, Audenaert, Van Acoleyen and
Verstraete, arXiv:1411.0680 (abstracts read). This gives an area law near a product state too. The local dimension enters the bound of the rate, so it does not apply as it stands to links with
infinitely many states.

**Other results nearby.** Gibbs states, and ground states under a condition on the density of states, have PEPS with a bond dimension `(N/ε)^{O(β)}` and `N^{O(log N)}`: arXiv:1406.2973 (abstract read). An expansion of the entropy of
`SU(N)` Yang–Mills theory at strong coupling, by the replica method and not a proof, gives an area law up to the third order: arXiv:1503.01766 (abstract read). For one space dimension, bosons and the
specific heat see `area_law_result.md`.

**What was searched and not found**: a strict area law from a gap in two dimensions for infinitely many states at a site, or for a Hamiltonian lattice gauge theory; an approximation in norm by PEPS for such systems.

## What a reader should know before using the statements

- **The area law here is one of the entropy, not of the Wilson loops.** A gap alone is not expected to give an area law of the Wilson loops: theories with a finite gauge group are believed to have a gap
  at weak coupling and not to confine (arXiv:2006.16229, `main.tex`, line 520). For the Wilson loops an area law is proved at strong coupling only, by a separate argument with the centre of the group
  (`LGT.YangMills.wilsonLoop_area_law_specialUnitary`).
- **The bound for the PEPS is asymptotic.** The exponent `w` is at least `685013510424821760`, the congestion of the routing in TNLean's proof. An exact network of the state has a bond dimension
  of at most `q^{O(L²)}`, `q` the number of states of a vertex, which is below `A L^w` until `L` is of the order `10⁸` (an estimate). So the theorem says that the growth is polynomial, and nothing about lattices that anyone simulates.
- **The physical space of a tensor grows** like a power of `log L`, with the cutoff of the links. The family does not have a fixed local dimension.
- **The constants depend on the coupling.** They do not depend on `L`, at fixed `N` and `g`. Nothing is uniform for `g → ∞` or as the gap closes.
- **The lattice.** The links are those that begin at the `L × L` vertices, with ends among `(L+1) × (L+1)`. The `2L` links that leave the square lie in no plaquette, and the Gauss law at their ends forces them into
  the constant function. So `Ω` is the ground state of the ordinary open `L × L` lattice with its `(L-1)²` plaquettes, times `2L` links without flux.
- **The entropy** is that of the state in the tensor product of the spaces `L²(G)` of the links, for the links that begin in a set of vertices. The same bounds are proved for
  the algebra of the gauge-invariant operators of the region, as an infimum over complete measurements by its minimal projections (`LGTLean/Examples/GaugeAlgebraAreaLaw.lean`). For `U(1)` this is proved to be the
  same number. For the gauge field of a compact group of matrices the infimum is proved to be the entropy of the state on the algebra with its electric centre, and the difference to be `∑ p_k log d_k` (`area_law_gauge_algebra.md`).
- **Fermions**: at strong coupling and with a large mass the gap on the gauge-invariant states and the area law are proved for a group with a central element that acts as the fermion parity
  (`LGT.YangMills.IsLinkBasis.exists_groundState_fermions`, `area_law_matter.md`), with `SU(N)`, `N` even, and `U(N)` as explicit cases (`LGT.YangMills.exists_hasFermionAreaLaw_specialUnitary`, `exists_hasFermionAreaLaw_unitary`). In the same cases the ground state is within `3/(2 (L + 1))` of a gauge-invariant **fermionic** projected entangled pair state with bond spaces of dimension at most `A (L + 1)^w` (`exists_hasFermionicPEPS_specialUnitary`, `exists_hasFermionicPEPS_unitary`). For every `N`, `SU(3)` included, the gap on all states and the area law are proved on every finite lattice by an expansion (`LGT.YangMills.IsLinkBasis.exists_groundVector_fermions`), and the expansion gives a fermionic network (`LGT.YangMills.exists_groundVector_fermionicNetwork_specialUnitary`, `peps_from_expansion.md`).
- **Not covered**: a proof of the gap at weak coupling, the continuum limit, the implication from a gap in three space dimensions, projected entangled pair states with light fermions for a group without a parity element in a sector with an odd number of fermions, and with matter on an open square, or with fermions, the bound of the electric energy, which is a second hypothesis next to the gap.
