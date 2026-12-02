# Examples

Every worked example of the sources gets a file under `LGTLean/Examples/`
(or, for a model with its own theory, `LGTLean/Models/`). An example file
instantiates the general definitions with the source's group, representation,
lattice and couplings, and proves the facts the source states about that
example. This table is the index; its status column is updated with the work.

Line numbers refer to the sources at the versions pinned in
`scripts/fetch_papers.py`.

## Hamiltonian lattice gauge theory

| Example | Source | Content to formalize | File | Status |
|---------|--------|----------------------|------|--------|
| Lattice Schwinger model (`U(1)`, staggered matter, open chain) | 1305.3765 `eq:Hferm`, `eq:Hspin`, `eq:H`, lines 243–299 | Gauge invariance; elimination of the gauge field; Gauss-law subspace; couplings of the source | `Models/Schwinger/` | done |
| `ℤ_N` truncation of the Schwinger model | 1305.3765 (practice), 1409.3085 line 61 | Same effective Hamiltonian for `N` large | `Models/Schwinger/Truncation.lean` | done |
| `U(1)` with hard-core matter on any lattice | 1905.00652 lines 299–400 | Elimination of matter; Gauss-law subspace | `Models/FluxMatter/` | done |
| Pure gauge theory on a ring | 1409.3085 lines 397, 593–601 | Gauge-invariant states are class functions of the holonomy | `Models/PureGauge/Ring.lean` | done |
| `ℤ₂` pure gauge theory on the square torus | 1409.3085 `mag`, `discmag`; 1407.1025 lines 249–265 | Plaquette operators are diagonal with eigenvalue the product of the four signs; gauge invariance | `Examples/Z2Square.lean` | done |
| `ℤ_N` gauge theory with hard-core matter on the square torus | 1409.3085 line 61, 426; 1607.08121 `ℤ₃` | Instance of the general model with plaquettes; gauge invariance | `Examples/ZNSquare.lean` | done |
| `U(1)` with hard-core matter on the square torus | 1905.00652 lines 82–148 | Matter elimination with plaquettes on the square lattice | `Examples/U1Square.lean` | done |
| Dihedral group `D₃` | 1409.3085 lines 308–309, 645–678; 1804.02082 lines 634–1098 | The two-dimensional irreducible representation; three conjugacy classes; character table; Wilson-loop eigenvalues `2, 0, -1` | `Examples/D3.lean` | done |
| Truncated `U(1)` flux link | 1409.3085 lines 569–573 | Gauge invariance of the truncated theory; non-invertibility | `Realization/CutoffFlux.lean` | done |
| `SU(2)` link truncated at `J_max = ½` | 1409.3085 lines 680–748 | The five-state link space; the `2 × 2` matrix `U^{1/2}`; transformation laws; `Tr(U†U)` formula | `Examples/SU2Half.lean` | done |
| `SU(2)` in one dimension, colour-neutral basis | 1707.06434 lines 107–470 | Reduced basis; dimension formula; reduced Hamiltonian; exactness of `j_max ≥ N/4` | `Reduction/ColourSinglet/Flux.lean`, `Reduction/ColourSinglet/Dimension.lean`, `Reduction/ColourSinglet/Truncation.lean`, `Reduction/ColourSinglet/Hopping.lean`; `Models/SU2Chain/` | combinatorics done: the fluxes `j_k = j_0 + Σ q_p` of the reduced basis and the physical words (lines 160–174), `d_{N,phys} = 4^N - Σ_k C_k 4^{N-k}` and `t_N = C_{N+1}` (lines 342–370; Touchard's identity not formalized), `j_k ≤ min(k, N-k)/2 ≤ N/4` in the sector `j_0 = 0 = j_N` so the truncation at `j_max ≥ N/4` keeps every physical word (line 199), the transitions of the hopping table keep `q_k + q_{k+1}` and change only the flux between the two sites (lines 398–428); link dimensions (line 157) are `Examples/SU2Half.lean` (`six_mul_sum_sq`). The reduced Hamiltonian with fermions (`W_0`, `V`, the isometry `M_loc`) is planned (needs fermionic matter) |
| `SU(2)` string breaking setup | 1505.04441 lines 61–122 | Hamiltonian with `j ≤ ½` links; static charges | `Models/SU2Chain/Defs.lean`, `Realization/SU2Fermion.lean`, `Gauge/JordanWigner.lean` | done: gauge invariance of the Hamiltonian with Jordan–Wigner hopping, the strong-coupling vacuum satisfies the Gauss law and is an eigenvector of the electric and mass terms, the string operator is gauge invariant, `(Q^α)² = ¼(n_r - n_g)²`; the excitation energy of the string and the spin form of the appendix planned |
| Elimination of fermionic matter (`U(N)`, `SU(2N)`, `ℤ_{2N}`) | 1805.05347 | The transformation `𝒰` and the transformed Hamiltonian | `Reduction/FermionElimination/` | core done in any algebra with the relations of the source: `V² = 1`, `VUV`, `ctrans`, `Urtrans` with the sign factors for any ordering of the links at a vertex, `η = cψ` hard-core bosons, invariance of `f f†`; the existence of `P` for every group with a central `z`, `D(z) = -1` (App. A; `Gauge/CentralParity.lean`); the transformed plaquette and meson terms and `statphys` planned |
| `ℤ_N` clock and shift operators | 1503.02312 lines 815–888 | `P^N = Q^N = 1`, `P† Q P = e^{iδ} Q`; Gauss law `∏ P† ∏ P`; electric term | `Examples/ZNClock.lean` | done (identified with `AbelianFlux.zmodLink`) |
| Spin-gauge truncation of cQED | 1503.02312 lines 1867–1898, `eq:HSG` | `U = L₊/√(ℓ(ℓ+1))` is a gauge link; matrix elements; `[L_z, L₊] = L₊`, `[L₊, L₋] = 2L_z` | `Examples/SpinGauge.lean`, `Realization/CutoffFlux.lean` (`weightedLink`) | done (integer `ℓ`) |
| Hyperfine realization of the `SU(2)` link at `J_max = ½` | 1503.02312 lines 2323–2347 | `M = U` on even links, `M† = U` on odd links | `Examples/SU2HalfHyperfine.lean` | done; `zcr16_hyperfine_hint_normalization.tex` |
| Two-boson (Schwinger) realization of the cQED link | 1503.02312 lines 2056–2085 | `L₊ = a†b` is a weighted raising, so the link is a gauge link; `[L_z, L₊] = L₊`, `[L₊, L₋] = 2L_z`, boson number conserved; spin-`ℓ` matrix elements for all `ℓ ∈ ½ℕ` | `Examples/SchwingerBosons.lean` | done |
| `SU(2)` prepotential link `U = U_L U_R` | 1503.02312 lines 2116–2150 | Untruncated link from two doublets of bosons; left and right laws | `Examples/SU2Prepotential.lean`, `Realization/Boson.lean`, `Examples/SchwingerBosons.lean` | done: `U U† = U† U = 1` on `N_L = N_R`, `[L_T, U] = T U`, `[R_T, U] = U T` for traceless `T`; `L² = (N/2)(N/2+1)` |
| Truncated rotation matrices for any `J_max` and `j` | 1503.02312 lines 2199–2251 (`USum`) | Truncated link as a sum over Clebsch–Gordan blocks; the `trace` formula holds for `j = ½` only (reported in `docs/sources/1503.02312.md`, to verify) | `Realization/RepresentationBasis.lean` | done for arbitrary intertwiners (any truncation is a gauge link; corrected trace formula, `zb14_truncated_trace.tex`); explicit `SU(2)` Clebsch–Gordan coefficients not formalized |
| Strong-coupling energies and flux tubes | 1503.02312 lines 1095–1157 | `L² U \|0⟩ = C₂ U \|0⟩`; flux-tube energy proportional to length | `Examples/SU2HalfGenerators.lean` | `SU(2)` at `J_max = ½` done (generators of traceless `T`, generator relations, `L² = R² = j(j+1)`, `L² U\|0⟩ = ¾ U\|0⟩`); `U(1)` flux tube on any lattice, its energy `g²/2 · R` and its minimality in the two-charge sector in `Examples/StrongCouplingU1.lean`, `Gauge/FluxTube.lean` (the minimality, only asserted in the source, proved with a potential of slope at most one) |
| Sum Gauss law of the atomic simulator and its staggered sign change | 1503.02312 lines 1838–1850, `eq:modgauss`, `eq:cantrans` | The sum Gauss law is `(-1)^{m+n}` times the divergence Gauss law of the transformed field | `Examples/SumGaussLaw.lean` | done (any bipartite lattice) |
| Plaquettes from a Gauss-law penalty | 1503.02312 lines 1749–1834 | Exact second-order operator identity; the low-energy statement is perturbative | | planned (perturbative) |
| Loop method: plaquettes from virtual loops of ancillary fermions | 1503.02312 lines 2367–2379 | Odd orders of the ancilla hopping vanish; the plaquette appears at fourth order | | planned (perturbative; needs fermionic matter) |

## Tensor network states

| Example | Source | Content to formalize | File | Status |
|---------|--------|----------------------|------|--------|
| Local symmetry of a matter MPS is trivial | 1708.00362 Theorem 1 | For normal tensors | `States/LocalSymmetry.lean` | done (normal tensors) |
| Clebsch–Gordan tensor | 1708.00362 `ex:Aconstr1`, line 2339 | Symmetric and injective; orthonormal for unitary coupling | `Examples/MPS/ClebschGordan.lean` | done (any representations and invertible coupling matrix) |
| `D₁₀` example: local symmetry without global symmetry | 1708.00362 Prop 11, lines 2419–2571 | Explicit tensors with the local symmetry, no global symmetry for `A`, no local symmetry for `B` | `Examples/MPS/D10.lean` | done |
| `SU(2)` MPS with Gauss law | 1708.00362 lines 2590–2693 | Virtual Gauss laws of `A` and `B`; lattice Gauss law `eq:GaussLaw2` | `Examples/MPS/SU2Gauss.lean`, `States/GaussLaw.lean` | done (any generators and invertible coupling matrix) |
| `ℤ₂` gauge–Higgs PEPS; toric code from the product state | 1407.1025 lines 249–283 | Gauss projector, CNOT disentangler, gauged `|+⟩^{⊗V}` is the toric code, filtered states | `Examples/Z2GaugeHiggs.lean`, `Examples/PEPS/Z2GaugeHiggs.lean` | done (any finite graph; PEPS forms of bond dimension 4 and, for the toric code, 2, kept under filtering of the links) |
| Square-lattice gauge-invariant PEPS | 2410.18947 lines 304–526 | Sufficiency of `eqB` and `eq:13` for gauge invariance; the regular-representation demonstration of `sec:demo` (`eq:13` with `V_L = L`, `V_R = R`, `eqB`, invariance) | `States/PEPS/GaugeInvariance.lean`, `Examples/PEPS/RegularGroup.lean` | done (any lattice and the square torus; `R_g^†` read on the dual legs, `docs/paper-gaps/bgmpzc24_regular_demonstration.tex`; the converse, necessity, is not formalized) |
| `U(1)` and `SU(2)` gauge-invariant PEPS | 1511.08426 lines 336–765 | Construction and verification | `States/PEPS/GaugeInvariance.lean`, `Examples/PEPS/U1.lean` | partial (sufficiency of `eqsym1`, `eqsym2` on any lattice; the `U(1)` tensors with their explicit coefficients and gauge invariance, fluxes truncated to a finite set; the `SU(2)` Clebsch–Gordan vertex tensor and `eqBten2` not yet) |
