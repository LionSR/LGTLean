# The particle spectrum at strong coupling

Status: **the levels and the band of glueballs in Lean** (sections 1–3); for the band as a one-particle space with exponentially decaying hopping there is a paper argument (section 4), and the dispersion relation is open. No novelty is claimed for the levels (section 5).

## 1. All levels at once

Let `H₀ = Σ_b h_b` be a sum of energies `h_b ∈ {0} ∪ [J, ∞)` of the configurations of finitely many sites, unbounded in general, which vanish together in one configuration `p` only. Let `V = Σ_X V_X` be local, with the size `a` relative to the energy. For the levels of `H = H₀ + V` on a closed subspace that contains `1_p` and is preserved by the local operators

`|E_k - E_0 - e_k| ≤ C a e_k` for every `k`,

with `e_k` the levels of `H₀`. `C` depends on the decay rate of the interaction only (`LGT.PatternGap.exists_levels`, `Reduction/PatternLevels.lean`).

*Proof.* The recursion of `Reduction/PatternGap.lean` gives, for each `n₀`, a unitary `U` and a number `E` with

`|⟨ψ, H ψ⟩ - E ‖ψ‖² - ⟨U ψ, H₀ U ψ⟩| ≤ C a ⟨U ψ, H₀ U ψ⟩ + η ‖ψ‖²`, `η = 3 J |𝔼| e^{-κ₀ n₀ / 2}`

(`LGT.PatternGap.exists_transform_two_sided`). Here `n₀` is a number of sites below which a local operator is a number on the configurations without energy. With one such configuration every `n₀` is allowed. By the minimax principle the levels are the same for all `U`, so `η → 0` at a fixed volume. `e_0 = 0` gives `|E - E_0| ≤ η`. ∎

The error is relative to `e_k`. For large `k` it is larger than the distance of neighbouring levels, so the statement identifies single levels, or groups of them, only at the bottom of the spectrum.

## 2. The pure gauge theory

`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `|β_p| ≤ θ ≤ x₀ a`, a compact group of matrices with a gap of `E²` on a link, no cutoff, gauge-invariant states, any finite lattice with plaquettes of four steps and at most `q` of them at a link. Then `|E_k - E_0 - e_k| ≤ K (θ/a) e_k` for all `k` (`LGT.YangMills.exists_levels_pureGauge`), the levels are the eigenvalues with multiplicity (`LGT.YangMills.exists_eigenvectors_pureGauge`), and for `SU(N)`, `N ≥ 2`, both are in `LGT.YangMills.exists_spectrum_specialUnitary`.

A Casimir number can belong to many representations, so a plaquette is not bounded relative to the energy `a E²` alone uniformly in the initial state. The energy of a link is split into two parts, one of which determines the representation.

## 3. The band of glueballs

`SU(N)`, `N ≥ 2`, on the torus `(ℤ_L)^D`, `L ≥ 5`, `|β_p| ≤ θ ≤ x₀ a`. Let `m = n_c |P|`, with `n_c = 2` for `N ≥ 3` and `n_c = 1` for `N = 2`. Above the ground state there are exactly `m` eigenvalues, with multiplicity, in `4 a C_F (1 ± K θ/a)`, and all others are at least `(1 - K θ/a) a (4 C_F + g)`, both measured from `E_0`. `x₀`, `K` and `g > 0` depend on `N` and `D` only, and `K x₀ (4 C_F + g) ≤ g/4` makes the band isolated (`LGT.YangMills.exists_glueball_band`, `Examples/GlueballBand.lean`).

*Proof.* Section 1 and the lowest levels of `H₀` (`LGT.YangMills.electric_levels_torus`, `Models/YangMills/GlueballLevels.lean`). The links with flux of a gauge-invariant state have no loose end, so there are none, or at least four.

1. Every link costs at least `C_F`, with equality for `N` and `N̄` only (`LGT.YangMills.eq_or_eq_of_casimir_eq`). *Proof.* Equality in the bound for the weights leaves a weight component `±1/N`, so the centre acts by `e^{±2πi/N}`; then `LGT.RepFunctions.eq_fundamental_of_casimir_eq`, for the representation or its conjugate.
2. Four links without a loose end form a plaquette, for `L ≥ 5` (`LGT.exists_links_eq_of_isLeafless`). For `L = 4` a line around the torus has four links.
3. For given representations on the links the dimension of the invariant states is `∏_v dim Inv_v` (`LGT.finrank_invariants_sectorGauge`). At a corner of the plaquette it is one if the representations fit together and zero otherwise, by Schur's lemma (`LGT.YangMills.IsSquare.finrank_invariants_eq_one`, `LGT.YangMills.IsSquare.labels_of_ne_bot`). So each plaquette carries one state for each orientation of the flux; for `N = 2` the two are the same.

`g` in Lean is the distance of `C_F` to the next Casimir number, at most `C_F`; it is not computed. On paper, with `C₂` the least Casimir number above `C_F`, `C₂ = 2` for `N = 2`, `3` for `N = 3`, `(N - 2)(N + 1)/N` for `N ≥ 4`, the distance from `4 a C_F` to the next level of `H₀` is `a min(2 C_F, 4 (C₂ - C_F))` for `L ≥ 6`, and `a min(C_F, 4 (C₂ - C_F))` for `L = 5`, where a loop around the torus has five links.

The theorem is a statement on eigenvalues in a finite volume. It does not show that the states of the band are localized excitations that move.

## 4. The band as a one-particle space (paper argument; only step 3 is in Lean)

**Claim.** In the setting of section 3 there is an orthonormal basis `φ_i` of the spectral subspace of the band, labelled by the plaquettes with an orientation, with `|⟨φ_i, H φ_j⟩ - (E_0 + 4 a C_F) δ_ij| ≤ K θ e^{-c dist(i,j)}`, uniformly in `L`.

1. *After the transformation* of section 1, `H' = U (H - E) U* = H₀ + Σ_X W_X + D`. Every `W_X` vanishes on the states without energy in `X`, from both sides, and is small relative to the energy in `X`, with a weight `e^{κ|X|}`. `‖D‖ ≤ η`, with `η → 0` for `n₀ → ∞` at a fixed volume.
2. *Weights.* The recursion has to be done with connected sets `X` only; the spaces of operators allow this, since the union of two connected sets that meet is connected. Let `F_i(x)` be the least number of sites in a connected set that contains `i` and all excited sites of `x`. If `⟨x, W_X y⟩ ≠ 0`, then `X` contains excited sites of `x` and of `y`, and `x = y` outside `X`, so `|F_i(x) - F_i(y)| ≤ |X|`. For a fixed configuration outside `X` the conjugation with `e^{εF_i}` changes a norm at most by the factor `e^{ε|X|}`. So `e^{εF_i} (Σ_X W_X) e^{-εF_i}` has the same bound relative to `H₀` with other constants, for `ε < κ`. `F_i` is bounded at a fixed volume, so the conjugate of `D` is as small as one likes, too.
3. *The graph.* Let `Q` be the projection on the unperturbed band. There `H₀ = ε₀ = 4 a C_F` exactly. The range of `Q + X`, `X = (1 - Q) X Q`, is invariant if `X = S (X Q W (Q + X) - W (Q + X))`, `S = (H₀ - ε₀)⁻¹ (1 - Q)`. After multiplication with powers of `H₀ + J` this is `y = T y Q w (Q + y) - S' w (Q + y)` with `‖S'‖, ‖T‖ ≤ q`, `‖w‖ ≤ s`, and it has a solution with `‖y‖ ≤ 4 q s` if `8 q s ≤ 1`. The weights `e^{εF_i}` commute with `H₀` and `Q`, so all conjugates of `y` have the same bound (`LGT.exists_bandGraph_conj`, `Reduction/BandGraph.lean`). No resolvent on a contour is needed.
4. *The hopping matrix.* `H' (Q + X) = (Q + X) h̃`, `h̃ = ε₀ Q + Q W (Q + X)`. On the state `i` of the band `F_i` has its least value, so the elements of `h̃` and of `X* X` decay like `e^{-ε dist(i,j)}`. Then `h = (1 + X*X)^{1/2} h̃ (1 + X*X)^{-1/2}`, with the power series of the roots, which has to be estimated with the conjugates by `e^{ε' dist(i, ·)}`. The eigenvalues of `h̃` are near `ε₀`, so by section 3 the range of `Q + X` is the spectral subspace of the band.

**A dispersion relation** needs in addition a basis that is covariant under translations; `U` is not known to commute with them. One route is to project the states `b_i Ω`, `b_i` the local operator that creates a plaquette, on the band. Not checked.

**Open**: quarks, with the lowest mesons and the sector with one more baryon; scattering. Continuum limit: nothing here applies, the coupling is strong and the lattice spacing fixed.

## 5. What is known

Yarotsky, arXiv:math-ph/0411042v1, treats `H₀ = Σ_x h_x` with `h_x ≥ 0` on single sites, possibly unbounded and on infinite-dimensional spaces, with a gap of at least one, and a perturbation by bounded terms `φ_x` of finite range. Theorem 1 there: if `sup ‖φ_x‖` is small, then for every finite volume `Spec(H_Λ - E_Λ) ⊂ ⋃_a {z : |z - a| ≤ c₂ sup ‖φ_x‖ a}`, `a ∈ Spec(H_{Λ,0})`, with `c₂` independent of the volume. This is the relative bound of section 1 for the spectrum as a set, uniformly in the volume, and it seems to apply to the pure gauge theory with the links as sites. Theorems 4 and 5 there treat, in infinite volume, a one-particle subspace with a real analytic dispersion relation, for an isolated non-degenerate eigenvalue of `h_x`, and the scattering of the particles.

What section 1 states beyond Theorem 1 is the comparison level by level, with multiplicity, and energies `h_b` that depend on more than one site. The glueballs are not covered by Theorem 4 there as it stands: a state of a single link with flux is not gauge invariant, and the particle of lowest energy lives on four links.

Bachmann, Dybalski and Naaijkens, *Lieb-Robinson bounds, Arveson spectrum and Haag-Ruelle scattering theory for gapped quantum spin systems*, construct scattering states for translation invariant gapped spin systems with single-particle states; only the abstract was read.

**Glueballs at strong coupling are known as particles in the Euclidean formulation, for `SU(2)`.** The papers are R. S. Schor, Nucl. Phys. B 222 (1983) 71, Nucl. Phys. B 231 (1984) 321 and Commun. Math. Phys. 92 (1984) 369. They could not be opened; what follows is the account in Faria da Veiga and O'Carroll, arXiv:2509.03513v2. There (`JMP_Resubmission_January_13_2026_YM_Charge_Conjugation_Elitzur_4D.tex`, line 214 and lines 636–644) Schor finds, for `SU(2)` in three Euclidean dimensions, a fixed lattice spacing and small `β = 1/g²`, one isolated one-glueball state with a dispersion curve and the mass `-4 ln β + r(β)`, `r` analytic, from the decay of the correlation of two plaquettes. For `SU(N)`, `N ≠ 2`, the same paper proves that the Hilbert space splits into two sectors of the charge conjugation, and expects one glueball in each. This agrees with the two orientations of section 3.

Differences to section 3: the Hamiltonian with continuous time and unbounded `E²`, a finite volume with constants uniform in it, all `N ≥ 2`, and the count of all states of the band. What Schor has and section 3 does not is the dispersion curve. Whether the statement of section 3 is in the literature for the Hamiltonian has not been settled.

Also seen, abstracts only: Faria da Veiga and O'Carroll, *Dynamical Eightfold Way in Strongly Coupled Lattice QCD*, with isolated dispersion curves of the baryons, Euclidean; Dahmen, *Strong coupling expansion for scattering phases in hamiltonian lattice field theories II*, the scattering of the lightest glueballs of `SU(2)` in 2+1 dimensions to second order, not rigorous. A search of the arXiv listing for further papers of Schor on the lattice found none.
