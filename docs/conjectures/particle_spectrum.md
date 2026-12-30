# The particle spectrum at strong coupling

Status: **the levels, the band of glueballs, the band as a one-particle space with exponentially decaying hopping, its Hamiltonian at a momentum, and for `SU(2)` the leading hopping, in Lean** (sections 1–6); **for `SU(2)` in two dimensions the dispersion relation in infinite volume, analytic and with its minimum at `k = 0`, in Lean** (section 7); **for `SU(2)` in every dimension the matrix of one glueball at a momentum in infinite volume, the mass gap of the infinite lattice to the second order, and that it is the energy of a glueball at rest, with a finite effective mass, in Lean** (section 8); **for `SU(3)` the splitting of the band in the first order, on the torus, with the charge conjugation of the two parts, and in infinite volume, the mass gap `(16/3) a - |β| + O(θ²/a)` of the infinite lattice, the full second-order torus band (`O(θ³/a²)`), the uniform second-order torus mass gap and its convergence to the infinite-volume mass gap `(16/3) a - x + (13/40 - 2(8D - 12)(11/612)) x²/a + O(x³/a²)`, attainment of this infinite-volume mass gap precisely at rest `k = 0` with a simple lowest Bloch root, holomorphic continuation near `0`, real analyticity along every momentum ray, strictly positive directional curvature (`HasQuadraticMinimum`, `BlochCurvature.lean`), and the exact `r^D` integrated density-of-states power law on an absolutely continuous band edge starting at the physical mass directly from weighted finite-torus counts sequentially and in simultaneously shrinking windows, plus finite-torus curvature recovery down to the first nonzero momentum and discrete `(2π/L)²`-scale mass-shell resolution (`GlueballEdgeThree.lean`, `GlueballEdgeCountThree.lean`, `GlueballCurvatureThree.lean`, `GlueballWindowLimitThree.lean`), and for all `N ≥ 2` the mass gap `4 a C_F + O(θ)`, plus for all `N ≥ 3` and `D ≥ 2` the second-order Bloch trace dispersion on every torus and in infinite volume, complete physical momentum eigenbases, a physical glueball band interval of length at least `x² / (a C_F (2N² - 1))`, directional glueball speeds of order `x²/a` on positive-measure sets in every direction, `Ω(L^D w/(x²/a))` distinct-momentum physical eigenstates in every small energy window on finite tori, recovery of the Bloch density of states from finite-torus physical excitation counts, its exact measure class (Lebesgue on the first band plus exact multiplicity atoms at the finitely many flat energies, zero singular continuous part), and incomplete late-time Bloch trace return vs. full finite-torus recurrence (`flatCount < D(D - 1)`), in Lean** (section 10); **for heavy staggered quarks the band of mesons at `2M + a C_F + O(θ²/a)` on the torus, for all `N ≥ 2`, and their energies in the second order, with `D - 1` flat bands of `D`, in Lean** (section 11). No novelty is claimed for the levels (section 9), nor for the values of the hopping and of the mass.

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

The theorem is a statement on eigenvalues in a finite volume. For the states see section 4.

## 4. The band as a one-particle space

**Theorem** (`LGT.YangMills.exists_glueball_particle`, `Examples/GlueballBand.lean`). In the setting of section 3 with `θ > 0` there is an orthonormal basis `Φ_i` of the spectral subspace of the band, `i = (p, s)` with a plaquette `p` and `1 ≤ s ≤ n_c`, and a Hermitian matrix `t` with

`H Φ_j = Σ_i t_ij Φ_i`, `|t_ij - (E_0 + 4 a C_F) δ_ij| ≤ K θ e^{-dist(i,j)/2}`.

`K` depends on `N` and `D` only. `dist` is the distance of the base points of the plaquettes in the maximum norm on the torus. For a compact group whose least Casimir number belongs to one representation and its conjugate: `LGT.YangMills.exists_glueball_basis`. For any isolated value of the electric energy on a finite lattice: `LGT.YangMills.exists_band_pureGauge`. Without gauge theory: `LGT.PatternGap.exists_local_band`.

*Proof.*

1. *After the transformation* of section 1, `H' = U (H - E) U* = H₀ + Σ_X W_X + D`. Every `W_X` vanishes on the states without energy in `X`, from both sides, and is small relative to the energy in `X`, with a weight `e^{κ|X|}`. `‖D‖ ≤ η`, with `η → 0` for `n₀ → ∞` at a fixed volume.
2. *Weights* (`Reduction/WeightedFamily.lean`, `Reduction/BandLocality.lean`). The recursion is done with connected sets `X` of links only; this is allowed, since the union of two connected sets that meet is connected. For a set `A` of links let `F_A(x)` be the least number of links in a connected set that contains `A` and all links of `x` with flux. If `⟨x, W_X y⟩ ≠ 0`, then `X` contains links with flux of `x` and of `y`, and `x = y` outside `X`, so `|F_A(x) - F_A(y)| ≤ |X|`. Let `G(x)` be the least value of `F_A` on the configurations that agree with `x` outside `X` and have flux in `X`. Then `F_A - G ∈ [0, |X|]`, and `G(x) = G(y)` if `⟨x, W_X y⟩ ≠ 0`. So the conjugation with `e^{εF_A}` costs the factor `e^{ε|X|}`, and `e^{εF_A} (Σ_X W_X) e^{-εF_A}` has the same bound relative to `H₀`, with the weight `κ - ε` left. `F_A` is bounded at a fixed volume, so the conjugate of `D` is as small as one likes, too.
3. *The graph* (`LGT.exists_invariant_graph`). Let `Q` be the projection on the functions with `H₀ = ε₀ = 4 a C_F`. The other values of `H₀` have a distance from `ε₀` that does not depend on the number of links (`LGT.exists_gap_sum`). The range of `Q + X`, `X = (1 - Q) X Q`, is invariant if `X = S (X Q W (Q + X) - W (Q + X))`, `S = (H₀ - ε₀)⁻¹ (1 - Q)`. After multiplication with powers of `H₀ + J` this is `y = T y Q w (Q + y) - S' w (Q + y)` with `‖S'‖, ‖T‖ ≤ q`, `‖w‖ ≤ s`, and it has a solution with `‖y‖ ≤ 4 q s` if `8 q s ≤ 1`. The weights `e^{εF_A}` commute with `H₀` and `Q`, so all conjugates of `y` have the same bound. No resolvent on a contour is needed.
4. *The hopping matrix* (`LGT.exists_band_frame`). `H' (Q + X) = (Q + X) h̃`, `h̃ = ε₀ Q + Q W (Q + X)`. With `v = (1 + X*X)^{-1/2}`, from a fixed point equation, so that its conjugates are bounded, too, `Z = (Q + X) v` satisfies `Z* Z = Q` and `H' Z = Z h`, and the conjugates of `h - ε₀ Q` are of the order `θ`. A state `u_i` of flux around the plaquette `i` lives on configurations with one value of `F_i`, four. On the state `u_j` the value of `F_i` is larger than `dist(i,j)`. This gives the decay of `⟨u_i, h u_j⟩`, and `Φ_i = U* Z u_i`.
5. *The whole band* (`LGT.eq_span_of_gap`). `H - E_0 - ε₀` is of the order `θ` on the span of the `Φ_i`. By section 3 the rest of the spectrum has a larger distance, so the span lies in the spectral subspace of the band, and the dimensions agree.

The theorem gives upper bounds. For `SU(2)` the leading hopping is computed in section 6. The localization of the states `Φ_i` themselves is not part of the statement.

## 5. The Hamiltonian at a momentum

**Theorem** (`LGT.YangMills.exists_glueball_dispersion`, `Examples/GlueballDispersion.lean`). Let in addition the couplings `β_p` depend on the directions of the plaquette only. There are constants `x₀, K, K'` that depend on `N` and `D` only, an orthonormal basis `Φ_{x,q}` of the band, `q = (μν, s)` the pair of directions and the orientation, and a Hermitian matrix `t`, with the properties collected in `LGT.YangMills.IsLinkBasis.IsCovariantBand` (`Models/YangMills/GlueballDispersion.lean`); in particular

* `H Φ_j = Σ_i t_ij Φ_i` and `|t_ij - (E_0 + 4 a C_F) δ_ij| ≤ K θ e^{-dist(i,j)/4}`;
* the translation `S_v` maps `Ψ_0` to `λ_v Ψ_0` and `Φ_{p,s}` to `λ_v Φ_{p+v,s}`, `|λ_v| = 1`, and `t` is invariant under translations;
* with `ε(k)_{qq'} = Σ_z e^{-ik·z} t_{(z,q),(0,q')}`, `q = (μν, s)`, an entire function of `k ∈ ℂ^D` with values in the matrices of the size `n_c D(D-1)/2`: `ε(k)` is Hermitian for real `k`, `|ε(k)_{qq'} - (E_0 + 4 a C_F) δ_{qq'}| ≤ K' θ` on the strip `Σ_μ |Im k_μ| ≤ 1/8`, and at the momenta `k` of the torus the plane waves `W_q = Σ_x e^{ik·x} Φ_{x,q}` satisfy `H W_{q'} = Σ_q ε(k)_{qq'} W_q`.

The plane waves are orthogonal (`LGT.inner_planeWave`), so the energies of the band are the eigenvalues of the matrices `ε(k)` at the momenta of the torus. For `D = 2` and `N = 2` the matrix is one function, the dispersion relation of the glueball in the finite volume. In general there are several branches, the eigenvalues of `ε(k)`; they need not be analytic where they cross. For a compact group: `LGT.YangMills.exists_covariant_glueball_basis`.

*Proof.* `U` is not known to commute with translations, so the basis of section 4 is not covariant. The new one is made from objects that are.

1. *The states created from the ground state* (`Reduction/CreatedStates.lean`, last clause of `LGT.YangMills.exists_glueball_frame`). Let `g_{p,s}` be the projection to the band of `tr U_p^{(†)} Ψ_0`. There is a number `ζ` with `1/2 ≤ |ζ| ≤ 1` and `|⟨Φ⁰_j, g_i⟩ - ζ δ_ij| ≤ K (θ/a) e^{-dist(i,j)/2}` for the basis `Φ⁰` of section 4: `tr U_p` acts on four links, and the difference between `U Ψ_0` and the empty state goes to `0` for `n₀ → ∞` at a fixed volume.
2. *The unperturbed states* (`Models/YangMills/LoopStates.lean`, `inner_loopOperator_specialUnitary`). The functions `tr U_p` and `tr U_p^†` are normalized, those of different plaquettes are orthogonal, and those of the two orientations are orthogonal for `N ≥ 3`, by a transformation of the centre on one link: the inner product is multiplied by `ω^{∓2} ≠ 1`, `ω` a primitive root of unity of the order `N`.
3. *Orthonormalization* (`LGT.exists_covariant_frame`, `LGT.exists_covariant_band_basis`). The Gram matrix of the `g_i` is close to `1` in a weighted norm, so its inverse square root exists and decays, and it commutes with the translations. This costs half of the decay rate.
4. *Translations* (`LGT.exists_phase_of_gap`). They commute with `H`; `Ψ_0` is the only eigenvector of `E_0`, so they multiply it by a phase, and they preserve the band.

**Not shown in this section.**

* That `ε(k) - E_0` converges for `L → ∞`, up to similarity. With one coupling for all plaquettes it does, for every `N ≥ 2` and `D` (sections 7, 8 and 10).
* That `ε(k)` depends on `k`. For `N = 2` see sections 6 and 8; for all `N ≥ 3` see section 10 (`exists_glueball_motion`, `exists_glueball_motion_infinite`, `exists_glueball_intervals`).
* That `λ_v = 1`. This would follow from `⟨1, Ψ_0⟩ ≠ 0`.

**Open**: with quarks (the band of mesons is in section 11) the motion of the mesons and the sector with one more baryon; scattering. Continuum limit: nothing here applies, the coupling is strong and the lattice spacing fixed.

## 6. The glueball of `SU(2)` moves

**Theorem** (`LGT.YangMills.exists_glueball_hopping`, `Examples/GlueballHopping.lean`). Let `N = 2`, `D` arbitrary, in the setting of section 5, `b_p = 2 Re β_p`. The basis `Φ_p` of the band, now one state for each plaquette, can be chosen as in section 5 and such that for `p ≠ q`

`|t_pq - τ_pq| ≤ K (θ³/a²) e^{-dist(p,q)/4}`, `τ_pq = - b_p b_q / (21 a)` if `p` and `q` have a common link, `τ_pq = 0` otherwise.

**Theorem** (`LGT.YangMills.exists_glueball_dispersion_square`, `Examples/GlueballSquareLattice.lean`). Let in addition `D = 2`, `b = 2 Re β`, `h = b² / (21 a)`. With the constant diagonal `m₀` of `t`, `|m₀ - (E_0 + 3 a)| ≤ K θ`,

* `|ε(k) - (m₀ - 2 h (cos k_1 + cos k_2))| ≤ K' θ³/a²` on the strip `|Im k_1| + |Im k_2| ≤ 1/8`;
* `E_1, …, E_m` are the values of `ε` at the momenta of the torus;
* `|ε(k) - ε(0) - 2 h (2 - cos k_1 - cos k_2)| ≤ K' (θ³/a²) (2 - cos k_1 - cos k_2)` for real `k`;
* if `21 K' θ³ < 8 a (Re β)²`, the minimum of `ε` over the real momenta lies at `k = 0`, and nowhere else modulo `2π`. So the glueball at rest has the least energy of the band, and the energies `E_1, …, E_m` are not all equal.

The last condition is `θ/a < 8 (Re β/θ)² / (21 K')`. If `β` is imaginary, the magnetic energy of `SU(2)` vanishes, since `tr U_p` is real.

*Proof.*

1. *The second order with an error of the third* (`Reduction/SecondOrderStep.lean`, `SecondOrderIdentity.lean`, `SecondOrderTransform.lean`, `SecondOrderBand.lean`). The recursion of section 1 is followed with the terms of the first and second order kept. With `B` the magnetic energy, `1` the state without flux and `u_p = tr U_p 1`, `t_pq - (E_0 + 3a) δ_pq` is, if the first order vanishes,

   `- ⟨B u_p, (H₀ - 3a)⁻¹ B u_q⟩ + ⟨B 1, H₀⁻¹ B 1⟩ δ_pq + O(θ³/a²) e^{-dist/4}`, both inverses without the states where they do not exist.

   The passage to the covariant basis of section 5 changes `t - (E_0 + 3a)`, which is of the second order, by a relative error `θ/a`, so by the third order only.
2. *Which terms contribute* (`Models/YangMills/PlaquettePairsSU2.lean`). `B = Σ_r b_r W_r`, `W_r = tr U_r`. The links of spin `1/2` in `W_r W_p 1` are those in exactly one of `r` and `p`. For `L ≥ 3` two plaquettes have at most one common link, and for `p ≠ q` the sets of `(r, p)` and `(s, q)` agree only if `(r, s) = (p, q)` or `(r, s) = (q, p)` (`LGT.eq_or_eq_of_symmDiff_links_eq`). The first order vanishes, since four links are not zero and not at least six.
3. *The values.* `W_p² 1` and `W_q² 1` have only the state `1` in common, with the coefficient one, so the first pair gives `-1/(3a)`: the glueball at `q` disappears, then one appears at `p`. For the other pair `W_q W_p 1` is normalized. Without a common link it has the energy `6a`, which gives `1/(3a)`, and the sum is zero. With a common link the two spins `1/2` there combine to spin `0` with the weight `1/4` and to spin `1` with the weight `3/4`; the energies are `9a/2` and `13a/2`, which gives `(1/4)/(3a/2) + (3/4)/(7a/2) = 8/(21a)`. The sum is `8/(21a) - 7/(21a) = 1/(21a)`.
4. *The sum over the torus* (`Reduction/BlochNearest.lean`, `LGT.norm_blochMatrix_sub_nearest_le`). In `D = 2` the plaquettes with a common link are the nearest neighbours.
5. *The hopping matrix is real* (`Models/YangMills/WaveConjugation.lean`, last clause of `LGT.YangMills.exists_covariant_glueball_basis`). The complex conjugation `C` of the wave functions in `L²(G^E)` is antiunitary, `C² = 1`, and commutes with `H` and with the gauge transformations. For `SU(2)` it commutes with `tr U_p`, which is real. So `C Ψ_0 = z Ψ_0`, `C` preserves the band, and it multiplies all created states, the projections of `tr U_p Ψ_0`, by `z`. Their Gram matrix is real, so is its inverse square root, and `C Φ_p = z' Φ_p` for all `p`.
6. *The minimum* (`LGT.abs_blochMatrix_sub_zero_le`). For a real matrix `ε(k) - ε(0) = - Σ_z t_{(z),(0)} (1 - cos(k·z))` at a real momentum, with the average over the two representatives of a component `L/2`. Since `1 - cos(k·z) ≤ 2 dist(z,0)² Σ_μ (1 - cos k_μ)`, the errors of the matrix elements add up to at most `K' (θ³/a²) Σ_μ (1 - cos k_μ)`.
7. *All energies.* A state `Ψ_j` of the band is not orthogonal to all plane waves, so `E_j = ε(k)` for one of them. The momentum `k_1 = k_2 = 2π⌊L/2⌋/L`, where `cos ≤ 0` for `L ≥ 5`, has a larger energy than `k = 0`.

8. *The diagonal and the mass* (`Models/YangMills/PlaquetteSquareSU2.lean`, `LGT.YangMills.IsLinkBasis.secondForm_self_two`; for all `D` and couplings that depend on the directions). In the formula of step 1 for `p = q` the states `W_r W_p 1` with different `r` are orthogonal. For `r = p` the state `W_p² 1` is the sum of `1` and of the state with spin `1` along `p`, which has the energy `8a`; both have the norm one, by the orthogonality of the characters (`LGT.YangMills.IsLinkBasis.norm_pairState_self`). This gives `b_p² (1/(3a) - 1/(5a))`. A plaquette `r` with a common link gives `- 8 b_r²/(21a)`, one without gives `- b_r²/(3a)`, and the energy of the ground state gives `+ b_r²/(3a)` for all `r`. So

   `t_pp = E_0 + 3a + 7 b_p²/(15a) - Σ_r b_r²/(21a) + O(θ³/a²)`, the sum over the plaquettes `r ≠ p` with a link in common with `p`.

   In `D = 2` there are four, so `m₀ = E_0 + 3a + (29/105) b²/a`, `b = 2 Re β`, and with the hopping the energy at rest is

   `ε(0) = E_0 + 3a + (3/35) (2 Re β)²/a + O(θ³/a²)` (`LGT.YangMills.IsLinkBasis.IsGlueballBand.norm_mass_sub_le`).

   So the magnetic energy raises the mass of the glueball in the second order, while the motion lowers it.

**Theorem** (`LGT.YangMills.exists_glueball_rest_cubic`, `Examples/GlueballCubicLattice.lean`). Let in addition to the setting of this section `D = 3`, `b = 2 Re β`. Three orthonormal vectors `w_1, w_2, w_3` of the band are eigenvectors of `H`, the translations multiply them by the same phases as the ground state, and up to `K' θ³/a²`, uniformly in the volume, their energies are

* `E_0 + 3a - (71/105) b²/a`, once;
* `E_0 + 3a - (11/105) b²/a`, twice.

*Proof.* A plaquette has a link in common with twelve others, four for each of the three pairs of directions (`Gauge/Lattices/HypercubicNeighbourCount.lean`, `LGT.card_common_link_three`). So the diagonal is `7/15 - 12/21 = -11/105` in units of `b²/a`, and `H` at the momentum zero is, up to the third order, the `3 × 3` matrix `E_0 + 3a - (11/105) b²/a - (4/21)(b²/a) J`, all elements of `J` equal to one, with the eigenvalues `3, 0, 0` of `J`. The eigenvalues of a Hermitian matrix close to this one are close to these, with the same multiplicities (`Net/NearlyRankOne.lean`, `LGT.exists_eigenvalues_near`).

**Theorem** (`LGT.YangMills.exists_glueball_levels_cubic`, `Examples/GlueballCubicLevels.lean`): the two upper states have exactly the same energy, for every `L ≥ 5` and in infinite volume. The band contains three linearly independent states `G_q` with the momentum zero, one for each pair of directions, which the permutations of the three axes permute, up to the phase by which they multiply the ground state. `Σ_q G_q` is an eigenvector with an energy `e_A`, and all `Σ_q u_q G_q` with `Σ_q u_q = 0` are eigenvectors with one energy `e_E`; `e_A` and `e_E` have the values above, up to `K'' θ³/a²`. In infinite volume the matrix `M(0)` of section 8 is `e_E + ((e_A - e_E)/3) J`.

*Proof.* A permutation of the axes maps a plaquette to a plaquette, possibly with the opposite orientation, and `tr U_p` of `SU(2)` does not depend on the orientation (`Models/YangMills/AxisPermutation.lean`). It commutes with `H`, so it permutes the projections of the created states on the band (`Examples/GlueballAxisSymmetry.lean`). Every bijection of the three pairs of directions is induced by a permutation of the axes, so the matrix of `H` in the basis `G_q` has equal diagonal elements and equal other elements.

   The same theorem has the reflections `x_i → -x_i` of the axes. They reverse links, so on the states they need the inversion of the group on these links; they are unitary operators `S_i` with `S_i² = 1` that commute with `H` and map `tr U_p` to `tr U_{r_i p}` (`Models/YangMills/LatticeSymmetry.lean` for every compact group and every symmetry of a lattice, `Models/YangMills/AxisReflection.lean`, `LGT.YangMills.IsLinkBasis.exists_axisReflection`). `r_i p` has the directions of `p`, so `S_i` multiplies the ground state and the three `G_q` by the same number. The permutations and the reflections generate the full cubic group. Relative to the ground state, the state `Σ_q G_q` is in its trivial representation `A_1` and the two others are in `E`, both with the parity `+`. In the usual naming by the continuum spin they are the `0⁺⁺` and two of the five components of the `2⁺⁺`; the charge conjugation is trivial for `SU(2)`. Nothing is shown on the other three components.

   The splitting is `(4/7) b²/a`. The state with the lower energy is in leading order the sum of the three directions, the other two transform as the two-dimensional representation of the cubic group. In contrast to `D = 2` the glueball at rest is lighter than `3a` in the second order.

**Not shown.**

* The value of `K'`.
* That the lowest energy of the band is exactly at rest is in section 8. The number by which a symmetry multiplies the ground state is one if the symmetry fixes the state without flux and commutes with `H` for all couplings `s β`, `0 ≤ s ≤ 1` (`LGT.YangMills.IsLinkBasis.IsCovariantBand.phase_eq_one`; for the translations `shift_phase_eq_one`). For the cubic group this has not been put into the theorems of this section.

## 7. The glueball of `SU(2)` in two dimensions in infinite volume

**Theorem** (`LGT.YangMills.exists_glueball_dispersion_infinite`, `Examples/GlueballIsolated.lean`; the function `F` is constructed in `Examples/GlueballInfiniteDispersion.lean`). There are `x₀, K, K', g > 0` such that for `|β| ≤ θ ≤ x₀ a` there is one function `F(k)` of `k ∈ ℂ²` with the following properties. Let `ε_L(k)` be the energies of the band of section 6 on the torus of period `L`, and `E_0(L)` the energy of the ground state.

* For every `δ > 0` there is an `L₀` such that `|ε_L(k) - E_0(L) - F(k)| ≤ δ` for all `L ≥ L₀` and all momenta `k` of the torus of period `L`. So `F` does not depend on a sequence of tori. All excitation energies of the band are values of `F` up to `δ` (`IsInfiniteDispersion.exists_energy`).
* `F` is holomorphic for `|Im k_1| + |Im k_2| < 1/16`, real for real `k`, and has the periods `2π`.
* `|F(k) - 3a| ≤ K' θ ≤ a min(1, g/4)`, and with `h = (2 Re β)²/(21a)`

  `|F(k) - F(0) - 2 h (2 - cos k_1 - cos k_2)| ≤ K' (θ³/a²) (2 - cos k_1 - cos k_2)` for real `k`.
* `|F(0) - (3a + (3/35)(2 Re β)²/a)| ≤ K' θ³/a²`, the mass of the glueball to the second order.
* If `21 K' θ³ < 8 a (Re β)²`, the minimum of `F` over the real momenta lies at `k = 0`, and nowhere else modulo `2π`.
* For every real `k` the energy `F(k)` is in the spectrum of the Hamiltonian `H` of the infinite lattice in the gauge-invariant sector. `H` is the generator of the dynamics in the Hilbert space of the vacuum `Ω`, the closure of `O Ω ↦ [H, O] Ω` for local `O` (`LGT.YangMills.IsLinkBasis.closure_infiniteVolumeHamiltonian`). The sector is the closed span of the vectors `X Ω` with gauge-invariant quasi-local `X`; there the vacuum has the energy zero, with a gap above it (`LGT.YangMills.IsLinkBasis.isGappedOperator_gaugeInvariantSector`).
* Every other point of the spectrum of `H` in the gauge-invariant sector is `0` or at least `a (3 + g/2)`. So the lowest excitations of the infinite system are one isolated band, the range of `F`.

*Proof.* The recursion of section 1 is not compared in two volumes.

1. *Without gauge theory* (`Reduction/AsymptoticVectors.lean`, `Reduction/AsymptoticBand.lean`, `Reduction/BandResolvent.lean`). Families of vectors `y_L` that are approximated by `X Ψ_0^{(L)}` with one local operator `X` for all large `L`, up to any `ε`, have converging scalar products, if the ground states converge on the local operators. If the local operators are a common core, the resolvents of `H_L - E_0^{(L)}` preserve these families, and so does the projection on an isolated band, as a uniform limit of polynomials in resolvents (`LGT.IsAsymptoticallyLocal.of_band`), and so does `H_L - E_0^{(L)}` on the vectors of the band.
2. *The hypotheses* (`Models/YangMills/LocalCoreLimit.lean`). For lattices that agree with `ℤ^d` on boxes that exhaust it, for instance the tori, the scalar products of the vectors `X Ω_L`, `X` local, converge, and these vectors are a common core of `H_L - E_L - e` for every number `e` (`LGT.YangMills.IsLinkBasis.isLocalCore`): the ground states converge, `[H_L, X]` does not depend on `L`, and the Hamiltonian of the infinite lattice is essentially self-adjoint on the local vectors. Here `Ω_L` is the ground state among all states, not only the gauge-invariant ones. It is `Ψ_0` up to a phase, with the energy `E_0` (`LGT.YangMills.IsLinkBasis.exists_phase_groundVector`, `Models/YangMills/InvariantGroundState.lean`), and the self-adjoint operator is `H` of sections 3 to 6 on its largest domain (`LGT.YangMills.IsLinkBasis.mem_generator_graph_iff`, `Models/YangMills/PureGenerator.lean`).
3. *The created states* (`Models/YangMills/GlueballLimit.lean`, `LGT.YangMills.exists_tendsto_projections`, for all `D`). Let `g_p` be the projection of `tr U_p Ψ_0` on the band, and `y_p = (H - E_0 - 3a) g_p`. For all plaquettes `p`, `q` of `ℤ^D` the numbers `⟨g_p, g_q⟩` and `⟨g_p, y_q⟩` converge. Uniformly in `L`, `|⟨g_p, g_q⟩ - |ζ|² δ_pq| ≤ K (θ/a) e^{-dist/4}` with `|ζ| ≥ 1/2`, and `|⟨g_p, y_q⟩| ≤ K θ e^{-dist/4}` (`Reduction/ProjectedStates.lean`).
4. *The energy.* In `D = 2` there is one plaquette for each point `x`. The vector `Σ_x e^{ik·x} g_x` is a multiple of `Σ_x e^{ik·x} Φ_x`, so an eigenvector, and at the momenta of the torus

   `(ε_L(k) - E_0 - 3a) Σ_x e^{ik·x} ⟨g_0, g_x⟩ = Σ_x e^{ik·x} ⟨g_0, y_x⟩`.

   The first sum is at least `1/8` in absolute value on the strip, and both sums converge uniformly there, to holomorphic functions (`Reduction/BlochLimit.lean`, `LGT.eventually_norm_torusSum_sub_le`, `LGT.differentiableOn_latticeSum`). So `F - 3a` is their quotient.
5. *Real momenta.* Every real `k` is a limit of momenta of the tori, so the bounds of section 6 for `ε_L(k) - ε_L(0)` hold for `F`.

6. *The spectrum of the infinite system.* The wave packet `w = Σ_x e^{ik₀·x} g_x` over a box with `N²` points has a norm of at least `N/3` on every large torus, and `‖(H - E_0 - F(k₀)) w‖² ≤ B (ε N² + 4 C N)`, with `B` fixed and `C` depending on `ε` only: in the plane waves the image is multiplied by `ε_L(k) - E_0 - F(k₀)`, whose square is at most `ε + C Σ_μ |e^{ik_μ} - e^{ik₀_μ}|²`, and the second term is a difference of neighbouring values of the wave packet, which vanishes except at the boundary of the box (`Reduction/WavePacket.lean`, `LGT.norm_wavePacket_sq_le`). For a fixed box `w` is approximated by one local operator on the ground states, and the approximation passes to the Hilbert space of the infinite lattice (`LGT.YangMills.exists_mem_graph_of_projections`, `Reduction/LimitVectors.lean`). Approximate eigenvectors belong to a point of the spectrum (`ManyBody.mem_spectrumSet_of_approx`, `Net/ApproximateEigenvector.lean`).

7. *Gauge invariance.* The whole Hilbert space also contains states with static charges, some of them with similar energies, so the statement is needed in the gauge-invariant sector. `tr U_p` commutes with the gauge transformations of `ℤ^2` (`Models/YangMills/GaugeInvariantLoops.lean`), so `tr U_p Ω` is in the sector, and the resolvents of `H` preserve it. The families of vectors on the tori that converge to a vector of a closed subspace preserved by the resolvents are a common core themselves (`LGT.isLocalCore_limitFamilies`), so steps 1 and 3 apply to them in place of the local operators, and the approximate eigenvectors are in the sector. No gauge-invariant local operators with a bounded commutator have to be constructed.

8. *No other spectrum* (`Models/YangMills/GlueballIsolated.lean`, `LGT.YangMills.notMem_spectrumSet_gaugeInvariantFlow`, for all `D`). Let `e` have a distance of at least `δ` from the levels of all large tori. Then `δ ‖w‖ ≤ ‖(H - E_0 - e) w‖` for the gauge-invariant states `w` of the torus, and the bound passes to infinite volume by the resolvents (`LGT.le_norm_of_finite_volumes`). For this the vectors of the sector must be approximated by gauge-invariant vectors of the tori (`Models/YangMills/TorusGaugeInvariance.lean`). A local operator `Y` that is close to a gauge-invariant quasi-local operator almost commutes with all gauge transformations of `ℤ^2`; on a torus a gauge transformation acts on `Y Ω_L` through the links of `Y` only, as one of `ℤ^2` (`ManyBody.norm_commutator_productIsometry`); and a vector that all transformations of a group move by at most `δ` is at a distance of at most `δ` from an invariant vector, the vector of the smallest norm in the closed convex hull of the orbit (`ManyBody.exists_invariant_of_near`).

**The full band** (`LGT.YangMills.exists_scalar_glueball_band`). In square-lattice `SU(2)` there is a unitary map of the whole isolated band onto `L²` of the momentum torus. The translations multiply by `exp(-i k·z)` and `H` multiplies by `F(k)`. Thus the multiplicity is one almost everywhere. For small nonzero real `β` the energy distribution of every packet is absolutely continuous. In the corresponding Wannier basis, the position along each axis divided by time converges in law to the respective component of the group velocity. The initially localized Wannier state has front speed `8 β²/(21a) + O(|β|³/a²)` and the logarithmic tail bounds beyond the front have matching power `3/2` in the excess speed. See [completeness and propagation](../new-results/glueball_completeness.md) and `LGT.YangMills.exists_propagating_glueball_band`.

## 8. All dimensions, and the mass gap of the infinite lattice

`N = 2`, one coupling `β` for all plaquettes, `|β| ≤ θ ≤ x₀ a`, any `D`. At a momentum `k` there is one state for each pair of directions, so the band is a Hermitian matrix `ε_L(k)` of the size `D(D-1)/2`. The basis of the band is not unique, so the matrices of different tori can be compared up to similarity only.

**Theorem** (`LGT.YangMills.exists_glueball_matrix_infinite`, `Examples/GlueballIsolated.lean`; the matrix is constructed in `Models/YangMills/GlueballInfiniteMatrix.lean`, for every compact group with bands of one glueball on all tori). There is one matrix `M(k)`, holomorphic for `Σ_μ |Im k_μ| < 1/16` and with the periods `2π`, with the following properties.

* For every `δ > 0`, all large `L` and all momenta `k` of the torus there is an invertible `A` such that the elements of `A⁻¹ (ε_L(k) - E_0(L)) A - M(k)` are at most `δ`.
* For real `k` the matrix `M(k)` has the characteristic polynomial of a Hermitian matrix whose elements differ by at most `K' θ³/a²` from those of `3a + (7/15 - (8D - 16)/21) x - (x/21) B(k)ᵀ B(-k)`, `x = (2 Re β)²/a`. Here `B(k)` is the incidence matrix of links and plaquettes without signs: `1 + e^{ik_ν}` for the link direction `μ` and the plaquette directions `{μ, ν}` (`Gauge/Lattices/HypercubicLinkWaves.lean`).
* The spectrum of the Hamiltonian of the infinite lattice in the gauge-invariant sector consists of `0`, the eigenvalues of `M(k)` for the real `k`, all within `a min(1, g/4)` of `3a`, and real numbers of at least `a(3 + g/2)`.

**Theorem** (`LGT.YangMills.exists_mass_gap_second_order`, `Examples/GlueballMass.lean`). Let `D ≥ 2`. There is a number `m > 0` in this spectrum such that all other points are `0` or larger than `m`, and

`|m - (3a + (7/15 - (16D - 24)/21) (2 Re β)²/a)| ≤ K θ³/a²`.

The factor is `3/35` for `D = 2` and `-71/105` for `D = 3`, as in sections 6 and 7.

*Proof.*

1. *The limit.* As in section 7, with the vectors `g_{(x,q)}` for all pairs of directions `q`. In their plane waves `H - E_0 - 3a` has a matrix `N` with `S N = Y`, where `S` and `Y` are the matrices of the Fourier sums of `⟨g_0, g_x⟩` and `⟨g_0, y_x⟩` (`Reduction/BlochFrame.lean`, `LGT.exists_frame_matrix`). `S` is close to a multiple of the identity, so its inverse is bounded, and `N` converges (`Reduction/BlochMatrixLimit.lean`, `LGT.exists_matrix_limit`). The Hermitian matrices `ε_L(k) - E_0` are bounded, so a limit point exists, and it has the characteristic polynomial of `M(k)` (`LGT.exists_hermitian_limit`).
2. *The second order* (`Examples/GlueballSecondOrderMatrix.lean`). Two different plaquettes have at most one common link, so the hopping is `-x/21` times the number of common links, whose Fourier transform is `B(k)ᵀ B(-k)`. A plaquette has a link in common with `8D - 12` others.
3. *The spectrum.* The wave packets of section 7 with an eigenvector `v` of `M(k)` in the index `q` (`Reduction/WavePacketFrame.lean`) show that the eigenvalues belong to the spectrum. A number `e` that is not an eigenvalue of any `M(k)` has a distance from the levels of all large tori, since `det(M(k) - e)` is continuous and periodic, so bounded from below.
4. *The minimum* (`Net/MatrixRayleigh.lean`). At real `k` the elements of `B` have at most the absolute value `2`, a row has `D - 1` of them that are not zero and a column two. So `‖B v‖² ≤ 8(D - 1) ‖v‖²`, and for `k = 0` there is equality for the vector with equal components. The least point of the spectrum above `0` belongs to it, because a limit of real points of the spectrum of a self-adjoint operator does (`Net/RealSpectrumLimit.lean`).

**Theorem** (`LGT.YangMills.exists_mass_gap_at_rest`, `Examples/GlueballRestEnergy.lean`). Let `D ≥ 2`, and also `θ³ ≤ x₀ a (Re β)²`. Then `m = E(0)`, where `E(k)` is the least eigenvalue of `M(k)`, and for all real `k`

`c₁ x Σ_μ (1 - cos k_μ) ≤ E(k) - m ≤ c₂ x Σ_μ (1 - cos k_μ)`, `x = (2 Re β)²/a`, `0 < c₁ ≤ c₂` depending on `D` only.

So the mass gap is the energy of a glueball at rest. The minimum of `E` is at `k = 0` and nowhere else modulo `2π`, and `E(k) - m` is of the order `|k|²` near `k = 0`: the effective mass is finite and not zero, between multiples of `1/x`. The further assumption says that the second order is larger than the remainder of the third order; for real `β` and `θ = |β|` it is `|β| ≤ x₀ a`. For `Re β = 0` the second order vanishes and nothing is shown. The torus of every period `L ≥ 5` has the same bounds (`LGT.YangMills.IsLinkBasis.IsGlueballBand.exists_form_bounds`, `Examples/GlueballRestMinimum.lean`).

*Proof.* The hopping matrix `t` in the covariant basis is real, symmetric, and invariant under the translations and the permutations of the axes, which act transitively on the pairs of directions. So all its rows have the same sum `e`, which is an eigenvalue of `ε(0)`, and

`Re ⟨v, ε(k) v⟩ = e |v|² - ½ Σ_{z,q,q'} t_{(z,q),(0,q')} |v_q - e^{-ik·z} v_{q'}|²`

(`Reduction/BlochMinimum.lean`, `LGT.re_form_eq_sub`). The equal pair contributes nothing, so only the hopping enters. For plaquettes with a common link `-t` is `x/21 > 0`, and the sum of these squares is at least a multiple of `Σ_μ (1 - cos k_μ) |v|² + Σ_{q,q'} |v_q - v_{q'}|²` (`Gauge/Lattices/HypercubicNeighbourForm.lean`, `LGT.sum_le_neighbourForm`). The other elements are at most `K (θ³/a²) e^{-dist/4}`, and their squares add up to at most a multiple of the same sum (`LGT.sum_exp_mul_norm_sub_sq_le`). The upper bound is the form for the vector with equal components. Both bounds pass to the limit of infinite volume.

A numerical check of the second-order matrix alone, on `24^D` momenta for `D = 2, 3` and `10^4` for `D = 4`: the ratio of `E(k) - E(0)` to `x Σ_μ (1 - cos k_μ)` is `2/21` for `D = 2` and lies between `0.127` and `0.190` for `D = 3`, and between `0.143` and `0.190` for `D = 4`. The constants of the theorem are much worse.

**Multiplicity.** For every `D` the projected plaquettes form a Riesz basis for the band in infinite volume. The multiplicity of the translations at almost every momentum is `D(D-1)/2` for `SU(2)` and `D(D-1)` for `SU(N)` with `N ≥ 3` (`LGT.YangMills.exists_complete_glueball_band_specialUnitary`). In orthonormal coordinates the Hamiltonian acts by a Hermitian matrix similar to `M(k)` almost everywhere. See [the proof](../new-results/glueball_completeness.md).

**Not shown.** The lattice spacing is fixed and the coupling strong; nothing follows for the continuum limit. For `SU(2)` in `D ≥ 3`, `exists_mass_gap_at_rest` does not yet package its lowest branch into `HasQuadraticMinimum`, though `Reduction/BlochCurvature.lean` now proves holomorphy near `0`, real analyticity on every ray, and strictly positive directional second derivatives from `HasQuadraticMinimum` (applied to `SU(3)` in section 10). For `N = 3` and all `N ≥ 3` trace dispersion / band width see section 10; for `N ≥ 4` the full on-site second-order matrix and the momentum of the lowest single branch are not yet proved in Lean.

## 9. What is known

Yarotsky, arXiv:math-ph/0411042v1, treats `H₀ = Σ_x h_x` with `h_x ≥ 0` on single sites, possibly unbounded and on infinite-dimensional spaces, with a gap of at least one, and a perturbation by bounded terms `φ_x` of finite range. Theorem 1 there: if `sup ‖φ_x‖` is small, then for every finite volume `Spec(H_Λ - E_Λ) ⊂ ⋃_a {z : |z - a| ≤ c₂ sup ‖φ_x‖ a}`, `a ∈ Spec(H_{Λ,0})`, with `c₂` independent of the volume. This is the relative bound of section 1 for the spectrum as a set, uniformly in the volume, and it seems to apply to the pure gauge theory with the links as sites. Theorems 4 and 5 there treat, in infinite volume, a one-particle subspace with a real analytic dispersion relation, for an isolated non-degenerate eigenvalue of `h_x`, and the scattering of the particles.

What section 1 states beyond Theorem 1 is the comparison level by level, with multiplicity, and energies `h_b` that depend on more than one site. The glueballs are not covered by Theorem 4 there as it stands: a state of a single link with flux is not gauge invariant, and the particle of lowest energy lives on four links.

Bachmann, Dybalski and Naaijkens, *Lieb-Robinson bounds, Arveson spectrum and Haag-Ruelle scattering theory for gapped quantum spin systems*, construct scattering states for translation invariant gapped spin systems with single-particle states; only the abstract was read.

**Glueballs at strong coupling are known as particles in the Euclidean formulation, for `SU(2)`.** The papers are R. S. Schor, Nucl. Phys. B 222 (1983) 71, Nucl. Phys. B 231 (1984) 321 and Commun. Math. Phys. 92 (1984) 369. They could not be opened; what follows is the account in Faria da Veiga and O'Carroll, arXiv:2509.03513v2. There (`JMP_Resubmission_January_13_2026_YM_Charge_Conjugation_Elitzur_4D.tex`, line 214 and lines 636–644) Schor finds, for `SU(2)` in three Euclidean dimensions, a fixed lattice spacing and small `β = 1/g²`, one isolated one-glueball state with a dispersion curve and the mass `-4 ln β + r(β)`, `r` analytic, from the decay of the correlation of two plaquettes. For `SU(N)`, `N ≠ 2`, the same paper proves that the Hilbert space splits into two sectors of the charge conjugation, and expects one glueball in each. This agrees with the two orientations of section 3.

Differences to section 3: the Hamiltonian with continuous time and unbounded `E²`, a finite volume with constants uniform in it, all `N ≥ 2`, and the count of all states of the band. Schor has the dispersion curve, for `SU(2)` in three Euclidean dimensions; sections 5 and 6 have it in a finite volume, with constants uniform in the volume and with the leading term for `SU(2)`, and sections 7, 8 and 10 have the limit of an infinite volume. The values are known from perturbation theory in two dimensions: Dahmen, arXiv:hep-lat/9412080v1, equations (1.26)–(1.29), has for the same Hamiltonian, `(2/g²) H = Σ E² + κ Σ_p tr U_p` up to the sign of the second term, `κ = 2/g⁴`, the diagonal `29κ²/105`, the hopping `κ²/21` in absolute value and the energy `3 + κ² (3/35 + p̂²/21) + O(κ³)` of the lightest glueball, `p̂² = Σ_j 2(1 - cos p_j)`. With `a = 1`, `κ² = (2 Re β)²` these are the values of sections 6 and 7. That paper counts graphs and does not bound the remainder. No published series for `D = 3` was found in two web searches; the original work there is on `SU(3)`. Whether the statement of section 3 is in the literature for the Hamiltonian has not been settled.

**The Hamiltonian strong-coupling series** are older: J. Kogut, D. K. Sinclair and L. Susskind, *A quantitative approach to low-energy quantum chromodynamics*, Nucl. Phys. B 114 (1976) 199, and D. R. T. Jones, J. Kogut and D. K. Sinclair, Z. Phys. C 3 (1979) 29, with effective Hamiltonians and degenerate perturbation theory for the mass spectrum. Only a list of references with the first and an excerpt on the second were seen, in a search; their numbers are not compared with those here. The values in the first order, such as `(16/3) a ± β` for `SU(3)`, are elementary and are not claimed to be new. What the theorems add is the bound of the remainder, uniformly in the volume.

Also seen, abstracts only: Faria da Veiga and O'Carroll, *Dynamical Eightfold Way in Strongly Coupled Lattice QCD*, with isolated dispersion curves of the baryons, Euclidean. A search of the arXiv listing for further papers of Schor on the lattice found none.

## 10. The splitting for `SU(3)`, and what to expect for `N ≥ 3`

**Theorem** (`LGT.YangMills.exists_glueball_splitting`, `Examples/GlueballSplitting.lean`). `SU(3)`, the torus of the period `L ≥ 5` in any dimension, couplings `β_p` that depend on the directions of the plaquette only, `|β_p| ≤ θ ≤ x₀ a`. The band of one glueball has an orthonormal basis of eigenvectors, two for each plaquette `p`, with the energies

`|E'_{p,±} - (E_0 + (16/3) a ± |β_p|)| ≤ K' θ²/a`,

`K'` and `x₀` depending on `D` only. With one coupling of all plaquettes and `θ²/a` small compared with `|β|` these are two separate parts of the spectrum with one state for each plaquette.

*Proof.* The matrix `t` of `H` in the covariant basis is that of the first order, up to `K (θ²/a) e^{-dist/4}`, for every compact group (`first_order` in `LGT.YangMills.IsLinkBasis.IsCovariantBand`); the second order is separated from the first one by the comparison of `β` and `-β` (`LGT.YangMills.exists_secondForm_sub_bound`). The first order consists of integrals of three plaquettes. If these are not all equal, one of them has a link that the others do not have, and the integral vanishes; if they are, it is the integral of three characters over the group (`Models/YangMills/PlaquetteTriples.lean`). For `SU(3)` it is one for `(tr U)³` and `(tr U†)³` and zero otherwise. The eigenvalues follow from Weyl's bound and the test of Schur (`Reduction/EigenvalueMatching.lean`).

**Theorem** (`LGT.YangMills.exists_glueball_splitting_infinite`, `Examples/GlueballSplittingInfinite.lean`). `SU(3)`, the infinite lattice `ℤ^D`, one coupling `β`, `|β| ≤ θ ≤ x₀ a`. There is a matrix `M(k)` of the size `D(D-1)`, the limit of the matrices of the tori as in section 8. For every real `k` its eigenvalues with their multiplicities are `e_{q,±}`, one pair for each pair of directions `q`, with `|e_{q,±} - ((16/3) a ± |β|)| ≤ K' θ²/a`. They belong to the spectrum of the Hamiltonian in the gauge-invariant sector, and every other point of this spectrum is `0` or at least `a (16/3 + g/2)`.

**Theorem** (`LGT.YangMills.exists_mass_gap_three`, same file). Let `D ≥ 2`. There is a number `m > 0` in this spectrum such that all other points are `0` or larger than `m`, and

`|m - ((16/3) a - |β|)| ≤ K θ²/a`.

There is also a point of the spectrum at a distance of at most `K θ²/a` from `(16/3) a + |β|`, and every point is `0`, or that close to one of the two values, or at least `a (16/3 + g/2)` with the `g` of the previous theorem.

**Theorem** (`LGT.YangMills.exists_mass_gap_specialUnitary`, `Examples/GlueballMassUnitary.lean`). `SU(N)`, `N ≥ 2`, `D ≥ 2`, `C_F = (N² - 1)/(2N)`. The mass gap is a point of the spectrum, and `|m - 4 a C_F| ≤ K θ`. For `N = 2` and `N = 3` the theorems on the second and on the first order are sharper.

*Proof.* The limit of section 8 uses nothing of `SU(2)`: it holds for a compact group with bands as in `LGT.YangMills.IsLinkBasis.IsCovariantBand`, with a finite set `Q` of indices `q`, the directions of a plaquette with an orientation (`Models/YangMills/Glueball{Projections,Limit,PlaneWaves,InfiniteMatrix,Spectrum,Isolated}.lean`, `LGT.YangMills.exists_infinite_spectrum`, `LGT.YangMills.exists_mass_gap_first_order`). For `SU(3)` the first order has no matrix elements between different plaquettes, so at a momentum of the torus it is the same matrix for all momenta, and its characteristic polynomial passes to the limit.

**Theorem** (`LGT.YangMills.exists_glueball_parity`, `Examples/GlueballParity.lean`). `SU(3)`, the torus of the period `L ≥ 5`, real couplings `β_p` that depend on the directions only. The charge conjugation of the gauge field, `(Cψ)(U) = ψ(Ū)` (`Models/YangMills/FieldConjugation.lean`), commutes with `H` and fixes the ground state, `C Ψ_0 = Ψ_0`; so do the translations. The band has an orthonormal basis of eigenvectors, two for each plaquette, with `C = ±1` and the energies

`|E'_{p,±} - (E_0 + (16/3) a ± β_p)| ≤ K' θ²/a`.

Every other gauge-invariant eigenvector of the same parity that is orthogonal to `Ψ_0` has at least the energy `E_0 + (1 - K θ/a) a (16/3 + g)`. So, relative to the vacuum, the gap is `(16/3) a + min β_p` for `C = +` and `(16/3) a - max β_p` for `C = -`, up to `O(θ²/a)`; for the physical sign `β < 0` the lighter glueball has `C = +`. Not shown: the parities on the infinite lattice.

*Proof.* `C` exchanges the two orientations of a plaquette, so it exchanges the two states of the covariant basis at a plaquette, up to its phase `z` on the ground state, and `H` is diagonal in their sums and differences. The phase is one (`Models/YangMills/GlueballVacuumPhase.lean`, `Reduction/CouplingPhase.lean`): the gap above the ground state is at least `2 a C_F` for all couplings `s β`, `0 ≤ s ≤ 1`, so the ground states for two close values of `s` are not orthogonal and have the same phase, and at `s = 0` the ground state is the state without flux, which `C` fixes.

**Theorem** (`LGT.YangMills.exists_glueball_energies_three`, `Examples/GlueballBandThree.lean`; `LGT.YangMills.exists_glueball_gap_torus_three`, `Examples/GlueballGapThree.lean`; `LGT.YangMills.exists_glueball_mass_three`, `Examples/GlueballMassThree.lean`). `SU(3)`, `L ≥ 5`, arbitrary complex couplings `|β_p| ≤ θ ≤ x₀ a` on the torus. Centre-phase selection rules (`Reduction/ResolventForms.lean`, `Models/YangMills/{LoopPhases,PlaquetteSelection}.lean`, `LGT.YangMills.IsLinkBasis.match_twoSquares`) and exact two-square electric resolvent amplitudes (`Models/YangMills/PlaquetteContractions.lean`, `Examples/{GlueballSquareThree,GlueballResolventThree,GlueballFormThree}.lean`) match all `2|P|` band eigenvalues above `E_0 + (16/3) a`, counted with multiplicity, to the eigenvalues of the explicit Hermitian matrix `LGT.YangMills.glueballMatrixThree` within `K' θ³/a²`, uniformly in `L ≥ 5`. For uniform magnetic coefficient `β_p = -x` (`0 < x ≤ x₀ a`, `D ≥ 2`), the off-diagonal entries of `glueballMatrixThree` are nonpositive and its constant row sum is the least eigenvalue (`Examples/GlueballMinimumThree.lean`, `LGT.YangMills.isLeast_glueballShiftsThree`), so the variational mass gap on every torus `L ≥ 5` satisfies

`|E_1(L) - E_0(L) - massThree D a x| ≤ K' x³/a²`, `massThree D a x = (16/3) a - x + (13/40 - 2(8D - 12)(11/612)) x²/a`,

with quadratic coefficient `1109/6120` in `D = 2` (`LGT.YangMills.massCoefficientThree_square`) and `-217/2040` in `D = 3` (`LGT.YangMills.massCoefficientThree_cubic`). Moreover, for every `D ≥ 2` and small `x/a > 0`, the finite-torus masses (`Models/YangMills/GlueballTorusMass.lean`, `LGT.YangMills.IsLinkBasis.IsTorusMass`) converge as `L → ∞` to the least nonzero spectral point `r > 0` of the infinite-volume gauge-invariant generator (`Models/YangMills/GlueballMassLimit.lean`, `LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.exists_tendsto_mass`), which therefore obeys `|r - massThree D a x| ≤ B x³/a²` as well.

**Theorem** (`LGT.YangMills.exists_glueball_mass_at_rest_three`, `Examples/GlueballMassThree.lean`; `LGT.HasQuadraticMinimum.{exists_holomorphic,analyticAt_line,curvature,curvature_pos}`, `Reduction/BlochCurvature.lean`). In the same uniform-coupling `SU(3)` setting (`D ≥ 2`, `0 < x ≤ x₀ a`), covariant second-order hopping (`Examples/GlueballHoppingThree.lean`, `Reduction/BandCovariance.lean`, `Reduction/BandInvolution.lean`), oriented axis symmetry (`Models/YangMills/OrientedBandSymmetry.lean`), and torus Rayleigh bounds (`Examples/GlueballRestMinimumThree.lean`, `Gauge/Lattices/HypercubicInternal.lean`, `Reduction/BlochTransitive.lean`) pass to infinite volume (`Models/YangMills/GlueballRestLimit.lean`, `Net/{RayleighBounds,RayleighSeparation}.lean`, `Reduction/BlochQuadraticMinimum.lean`), showing that the infinite-volume mass gap `r` is attained **precisely at rest `k = 0` (mod `2π`)** (`F 0 = r`), with `HasQuadraticMinimum` giving two-sided bounds `(x²/(576 C_D a)) Σ_μ (1 - cos k_μ) ≤ F k - r ≤ (2 T_D x²/a) Σ_μ (1 - cos k_μ)` and a simple lowest Bloch root near `0` (`rootMultiplicity = 1`). By `Net/AnalyticEigenvalue.lean` and `Reduction/BlochCurvature.lean`, for any holomorphic Bloch matrix with `HasQuadraticMinimum`, this lowest sheet continues holomorphically near `k = 0`, is real analytic along every real line `t ↦ E(t • v)`, and has strictly positive directional second derivative bounded between `c₁ Σ_μ v_μ²` and `c₂ Σ_μ v_μ²` for every `v ≠ 0`. Furthermore (`Examples/GlueballEdgeThree.lean`, `Reduction/{BlochPeriod,BlochEdge,BlochEdgeMeasure}.lean`, `Net/QuadraticDensity.lean`, `LGT.YangMills.exists_glueball_edge_three`), the `SU(3)` first band begins with a purely absolutely continuous interval `[m, u)` (`m = E 0 < u = E(π,…,π)`, `(blochEnergyMeasure F).restrict (Iio u) ≪ volume`, no flat energy below `u`), and the integrated density of states obeys the exact quadratic band-edge power law `(blochEnergyMeasure F).real (Iic (m + r²)) / r^D → blochEdgeVolume E > 0` as `r → 0⁺`, realized directly by taking `L → ∞` on the weighted finite-torus excitation counts `(2π/L)^D #{j | E_L(j) - E_L(0) ≤ m + r²}` and then `r → 0⁺` (`Examples/GlueballEdgeCountThree.lean`, `Reduction/EnergyCount.lean`, `LGT.YangMills.exists_glueball_edge_count_three`), and also in any simultaneous shrinking-window limit `r_L → 0⁺, L r_L → ∞` (`Examples/GlueballWindowLimitThree.lean`, `Reduction/{MomentumCenter,BlochSampling,BlochWindowLimit}.lean`, `Net/QuadraticSampling.lean`, `LGT.YangMills.exists_glueball_window_limit_three`, `LGT.IsLocalEnergyLimit`), while at the first momentum scale `(2π/L)²` the same physical lists resolve the discrete integer-lattice curvature shells `Q(z) = (1/2) ∂_z² E(0)` (`z ∈ ℤ^D`) with heat-trace convergence `Σ exp(-t T_L) → Σ_z exp(-t Q(z))` and exact eventual threshold counts off the limiting shells (`Reduction/{MomentumIndex,LatticeEnergyLimit}.lean`, `LGT.YangMills.exists_glueball_scaling_limits_three`, `LGT.IsLatticeEnergyLimit.{heat,count_of_radius}`), while rescaled finite-torus energies `(G_L(r_L • u_L) j - m_L) / r_L²` recover the exact infinite-volume directional curvature `(1/2) (d²/ds²)|_{s=0} E(s • v)` down to the first nonzero torus momentum (`Examples/GlueballCurvatureThree.lean`, `Models/YangMills/{GlueballCurvature,GlueballRestLevels}.lean`, `LGT.YangMills.exists_glueball_curvature_three`). Not shown: counts with the endpoint on a limiting shell, possible splittings of levels within one shell at finite volume, normalizable eigenvectors of the infinite-volume Hamiltonian at energy `r`, spectral measures of individual vectors in the infinite-volume Hilbert space for `N ≥ 3`, upper-branch `SU(3)` dispersion, or the momentum of the lowest single branch for `N ≥ 4`.

**A smaller comparison constant.** The $C_D$ in this bound is now
$\max(1,D/4)$, for both the two-orientation comparison here and the
single-orientation estimate for `SU(2)`. Write $n=D(D-1)/2$ and $m=2n$.
The earlier comparison gave $17Dn+4n^2+1$ for one orientation and
$(1+m+m^2)(17Dn+4n^2+1)$ for both. In $D=3$ the constants go from
$190$ and $8170$ respectively to $1$. Other quantities such as $T_D$
and the small-coupling threshold can still depend on $D$.

The scalar [character estimate](../../LGTLean/Gauge/Lattices/HypercubicNeighbourSpectrum.lean)
factors the plaquette form through link amplitudes.
[The extension to arbitrary finite internal labels](../../LGTLean/Gauge/Lattices/HypercubicInternalSpectrum.lean)
uses complete coupling between the labels on adjacent faces. For vectors
$x,y$ on a finite label set, let $V(x)=\sum_{i,j}|x_i-x_j|^2$. For $|u|=1$,

$$
\sum_{i,j}|x_i-u y_j|^2
= \left|\sum_i x_i-u\sum_j y_j\right|^2 + \frac{V(x)+V(y)}{2}.
$$

Keep both halves of the variation and reverse the directed edges in one
sum. Each face has $8D-12$ neighbours and contributes one more copy of
its variation on itself. The form is exactly the scalar form of the sums
plus $8D-11$ times the sum of the internal variations. The raw comparison
constant is at most $D/4$, rounded up to at least one in the mass bound.
The [optimal leading coefficient](../new-results/su3_glueballs.md#the-cost-of-comparing-plaquette-forms)
is $1/4$ for every nonempty finite label space. The character bounds
use $L\ge 3$. The glueball applications still take $L\ge 5$.

**Both signs of the coupling and the relative dispersion.**
[The calculation](../new-results/su3_glueballs.md) extends the mass polynomial
to $\beta>0$, controls the error relative to $E(k)-E(0)$ for $\beta<0$,
and recovers the isotropic coefficient through second order. It also
gives two reductions of the Bloch calculation. The second-order characteristic
polynomial takes linear work in $D$ per evaluation. The exact spectrum
at negative coupling can be recovered, with multiplicities, from a matrix
of size at most $9m^2$ given access to a symmetric representative, where
$m$ is the number of distinct coordinate cosines.

**Theorem** (`LGT.YangMills.exists_glueball_motion`, `Examples/GlueballMotion.lean`; `LGT.YangMills.exists_glueball_motion_infinite`, `Examples/GlueballMotionInfinite.lean`; `LGT.YangMills.exists_glueball_intervals`, `Examples/GlueballIntervals.lean`). For **every `SU(N)` (`N ≥ 3`, `SU(4)` included)**, every `D ≥ 2`, and any small uniform nonzero real magnetic coefficient `x` (`|x| ≤ x₀ a`), the exchange rule for distinct squares (`Models/YangMills/PlaquetteExchange.lean`, `Examples/GlueballExchange.lean`, with `parallelExchange N = (4 C_F)⁻¹ / (4N² - 9)` and `oppositeExchange N = (4 C_F)⁻¹ / (2N² - 1)`) yields a basis-independent trace expansion (`Examples/{GlueballTraceStep,GlueballTrace}.lean`, `Reduction/BlochTrace.lean`, `Models/YangMills/GlueballTraceLimit.lean`):

`Re Tr M(k) - Re Tr M(0) = 4(D - 1) oppositeExchange(N) (x²/a) Σ_μ (1 - cos k_μ) + O(|x|³/a²) Σ_μ (1 - cos k_μ)`,

uniformly on every torus `L ≥ 5` and in the infinite-volume limit (`HasGlueballMotion`). In particular:

* On every torus `L ≥ 5`, every momentum subspace in the band has a complete orthonormal physical eigenbasis (`Models/YangMills/GlueballMomentum.lean`, `Reduction/BlochBasis.lean`, `IsCovariantBand.exists_momentum_basis`), every nonzero momentum has a different multiset of energies from rest (`HasGlueballMotion.roots_ne`), and there exist physical glueball eigenstates at rest (`χ = 1`) and nonzero momentum (`χ ≠ 1`) with energy difference bounded below by a positive constant times `x²/a`, uniformly in `L` (`IsCovariantBand.exists_glueball_pair`, `Reduction/BlochCorner.lean`).
* On the infinite lattice `ℤ^D`, the physical spectrum strictly between `0` and `a (4 C_F + g/2)` is the union of `D(D - 1)` compact intervals `[l_i, u_i] ⊂ [3 a C_F, 4 a C_F + a g/4]` (`Reduction/BlochLevels.lean`, `exists_glueball_intervals`), and at least one interval has length at least `4 oppositeExchange(N) (x²/a) = x² / (a C_F (2N² - 1))`.
* Every ordered level `F k i` is globally Lipschitz with speed `≤ V (x²/a)` across crossings (`Examples/GlueballSpeed.lean`, `Models/YangMills/BlochVariation.lean`, `Reduction/BlochSpeed.lean`), and in every unit direction `v` at least one ordered level has directional derivative `> (oppositeExchange(N) / D)(x²/a)/π` on a subset of `(0, π]` of Lebesgue measure `≥ (oppositeExchange(N) / D)/V` uniformly for `k` near rest (`Examples/GlueballSlopes.lean`, `Reduction/BlochSlopes.lean`, `LGT.YangMills.exists_glueball_speeds`).
* On every finite torus `L ≥ 5`, there is a rest energy `e₀` such that every energy window `[u, u + w] ⊂ [e₀ + o x²/a, e₀ + 3 o x²/a]` of width `w ≥ 4π V (x²/a)/L` (`o = oppositeExchange N`) contains at least `(o/(4π V))^{D-1} (w/(8π V x²/a)) L^D` physical glueball eigenstates with distinct translation characters (`Examples/GlueballWindows.lean`, `Models/YangMills/GlueballCount.lean`, `Reduction/{BlochGrid,EigenstateCount}.lean`, `LGT.YangMills.exists_glueball_windows`).
* For the Bloch density of states `blochEnergyMeasure F = Σ_i blochLevelMeasure (F · i)` on the infinite-volume first physical band `S = {e ∈ spec(H_∞) | 0 < e < a (4 C_F + g/2)}` (`Examples/{GlueballDensity,GlueballMeasureClass}.lean`, `Reduction/{BlochMeasure,BlochContinuousPart,BlochAtoms,BlochFullMeasure,BlochNullSets}.lean`, `Net/{AnalyticLevels,AnalyticLevelMeasure,AnalyticMultiplicity}.lean`, finite-matrix counterpart of Kuchment arXiv:1510.00971 Theorem 6.10 & Corollary 6.11): the flat energies `flatEnergies A` present at every momentum form a finite set, every atom `{z}` has exact weight `(inf_q rootMultiplicity z (A q).charpoly) · (2π)^D` (`LGT.IsOrderedBlochSpectrum.blochEnergyMeasure_singleton`), the restriction off `flatEnergies A` is purely absolutely continuous with no singular continuous part (`LGT.IsOrderedBlochSpectrum.blochEnergyMeasure_absolutelyContinuous`), `blochEnergyMeasure F s = 0 ↔ volume (s ∩ S) = 0 ∧ Disjoint s (flatEnergies A)` (`LGT.YangMills.exists_glueball_measure_class`), and at least one level obeys the uniform Lebesgue lower bound `(o/V)^{D-1} volume.restrict [F 0 i + o x²/a, F 0 i + 3 o x²/a] ≤ (V x²/a) blochLevelMeasure (F · i)` (`LGT.YangMills.exists_glueball_density`).
* In late-time Bloch dynamics and finite-torus convergence (`Examples/{GlueballReturn,GlueballRecurrence}.lean`, `Models/YangMills/{GlueballGrid,GlueballLevelLimit,GlueballList,GlueballMeasureLimit}.lean`, `Reduction/{MomentumGrid,MomentumSum,EigenstateList,BlochMeasureLimit,FiniteBandTrace,BlochReturn}.lean`, `Net/ReturnAmplitude.lean`, `LGT.YangMills.exists_glueball_return`, `LGT.YangMills.exists_glueball_recurrence`, `LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.isEnergyMeasureLimit`), the `(2π/L)^D`-weighted finite-torus physical excitation counts converge weakly to `blochEnergyMeasure F` (`IsEnergyMeasureLimit`), and the weighted finite-band traces `T_L(t)` converge pointwise in `t` to `charFun (blochEnergyMeasure F) t`; yet at every fixed torus `L ≥ 5` the trace has full recurrence `limsup_{t → ∞} ‖T_L(t)‖ = D(D - 1)(2π)^D`, whereas after the volume limit `limsup_{t → ∞} ‖charFun (blochEnergyMeasure F) t‖ = flatCount · (2π)^D` with integer `flatCount < D(D - 1)` (dropping by at least `(2π)^D`, ruling out uniform convergence over `t > 0`, and decaying to `0` iff `flatEnergies A = ∅`).

* For every `SU(N)` with `N ≥ 4` on tori `L ≥ 3` and arbitrary complex square-by-square magnetic couplings `β_p`, the linear term vanishes (`Examples/GlueballLinear.lean`, `LGT.YangMills.IsLinkBasis.firstForm_eq_zero`), the repeated same-square Wilson-loop resolvents are evaluated (`Realization/HaarPath.lean`, `Models/YangMills/PlaquetteReturn.lean`, `Examples/{DoubleCircuit,GlueballLocal,GlueballLocalResolvent}.lean`, `LGT.YangMills.IsLinkBasis.{resolventForm_self,resolventForm_neutral,resolventForm_reversal}`), the single-square orientation-reversal entry equals `(1/a)(N z²/((N²-1)(N²+1)) - 1_{N=4}(2/5) z̄²)` (`Examples/GlueballOrientation.lean`, `LGT.YangMills.IsLinkBasis.secondForm_reversal`, changing sign for real couplings between `SU(4)` and `SU(5)`), and every matrix element of the vacuum-subtracted second-order reduced form in the oriented square basis is identified with the Hermitian quadratically scaling matrix `glueballMatrix` (`Examples/GlueballForm.lean`, `LGT.YangMills.IsLinkBasis.secondForm_eq_glueballForm`, `LGT.YangMills.isHermitian_glueballMatrix`, `LGT.YangMills.glueballMatrix_scale`).

Section 8 gives the translation multiplicity of the full infinite-volume band. For `N ≥ 3` the results here leave open the measure class of individual packets, exclusion of all flat energies and, for `N ≥ 4`, uniform matching of the physical band eigenvalues to `glueballMatrix` and the momentum of the lowest branch.

**The rest of this section is a paper argument and not in Lean.** One coupling `β` of all plaquettes, `C_F = (N² - 1)/(2N)`, `ε₀ = 4 a C_F`. A plaquette carries two states, `|p,+⟩ = tr U_p |0⟩` and `|p,-⟩ = tr U_p† |0⟩`, which the charge conjugation `C` exchanges. `C` commutes with `H` for real `β`, so then the band consists of a part with `C = +` and one with `C = -`, to all orders.

**`N = 3`: the quantum numbers.** The matrix element `⟨p,+| H |p,-⟩ = β̄ ∫ conj(tr U)³ dU` is `β̄`, since `3 ⊗ 3 ⊗ 3` contains the trivial representation once. All other elements of the magnetic energy in the band vanish by the centre of `SU(3)`: with different plaquettes there is a link with flux on one side only. So the first order is `[[0, β̄], [β, 0]]` on each plaquette, with the eigenvalues `±|β|`, and the band splits into two bands of the same number of states,

`E - E_0 = (16/3) a ± |β| + O(θ²/a)`.

For real `β` the state with `C = +` has the energy `(16/3) a + β`. In the Kogut–Susskind Hamiltonian, `a = g²/2` and `β = -1/(2g²) < 0`, the `C = +` states are lower by `1/g²`. If `β` is not real, `C` maps `H_β` to `H_{β̄}` and is not a symmetry. The splitting is still `2|β|` in the first order; the states are `e^{-iφ/2} |p,+⟩ ± e^{iφ/2} |p,-⟩` for `β = |β| e^{iφ}`, and are no eigenvectors of `C`. In two dimensions the product of `C` with the reflection of one axis remains a symmetry, since this reflection reverses the orientation of every plaquette; for `D ≥ 3` a reflection reverses only the plaquettes that contain the axis. In `D = 3` the lower band at rest is a scalar and a doublet, `0⁺⁺` and `2⁺⁺`, which only the second order separates; the upper one is a triplet, the axial vector `1⁺⁻`, since `|p,+⟩ - |p,-⟩` changes the sign with the orientation of `p`.

**`N ≥ 4`: the second order.** `∫ (tr U)³ = 0`, so the first order vanishes, and the splitting is of the order `|β|²/a`. For two plaquettes with one common link, the intermediate states with both plaquettes excited have on this link the representations of `N ⊗ N` or of `N ⊗ N̄`, depending on the orientations. With the weights `dim/N²` the hopping is `|β|²/a` times

* `h_P = N/(2(N² - 1)) - (N + 1)/(2(N - 1)(2N + 3)) - (N - 1)/(2(N + 1)(2N - 3))` for the same direction on the link,
* `h_A = N/(2(N² - 1)) - 1/(N(N² - 1)) - (N² - 1)/(N(2N² - 1))` for opposite directions.

At `N = 2` both formulas give `-1/21`, the value of section 6 in units of `(2 Re β)²/a`. Both numbers are negative for `N = 3, 4, 5, 6, 10`. On the plaquette itself the element between `|p,+⟩` and `|p,-⟩` is `(β̄²/a) N/(N⁴ - 1)`, from the intermediate states without flux and in the adjoint representation, and for `N = 4` there is in addition `-(2/5) β²/a` through the antisymmetric tensors. In `D = 3` at rest, in units of `β²/a` for real `β`, relative to `4 a C_F`:

| `N` | `C = +`, once (`0⁺⁺`) | `C = +`, twice (`2⁺⁺`) | `C = -`, three times (`1⁺⁻`) |
|---|---|---|---|
| 4 | -0.7586 | -0.6779 | 0.0832 |
| 5 | -0.1406 | -0.1013 | -0.1213 |
| 6 | -0.0730 | -0.0509 | -0.0625 |

In `D = 3` the lowest state is the `0⁺⁺` in these cases. For `N ≥ 5` the `1⁺⁻` lies between the other two. These numbers have been computed once, by hand and with rational arithmetic, and only `h_P` and `h_A` at `N = 2` have been compared with an independent value. 

**Comparison with the literature for `SU(3)`.** Carlsson, arXiv:hep-lat/0309138v1 (a thesis), has the number of trivial representations in products of `3` and `3̄` (`chap4.tex`, lines 192–202); for three factors `3` its formula gives one, as used here. For the glueballs of one plaquette in three dimensions it assigns the sum of the two orientations to `0⁺⁺` and the difference to `1⁺⁻` (`chap7.tex`, lines 777–778), as above. The strong-coupling series of the `0⁺⁺`, `1⁺⁻` and `2⁺⁺` masses for `SU(3)` in this formulation is due, according to this thesis, to C. J. Hamer, Phys. Lett. B 224 (1989) 339. That paper could not be opened, so **the coefficients of the first and of the second order are not compared with a published series**. The splitting in the first order is certainly not new. For `N ≥ 4` no published series was found.

**What a proof needs.**

1. *`N ≥ 4`.* Momentum dependence of the Bloch trace, distinct-momentum physical eigenstates, and a band interval of length `≥ x²/(a C_F (2N² - 1))` are now **proved in Lean** (`exists_glueball_motion`, `exists_glueball_motion_infinite`, `exists_glueball_intervals`). Still open for `N ≥ 4`: the on-site second-order matrix (confirming vanishing first order and the `O(θ²/a)` mass gap) and identifying which momentum minimizes the lowest individual branch.
2. *The least energy at rest for `N = 3`.* **Proved in Lean** (`LGT.YangMills.exists_glueball_mass_at_rest_three`, `Reduction/BlochCurvature.lean`; see theorem above).

## 11. Mesons with heavy quarks

One species of staggered quarks in the defining representation, `m_x = ± M`, `M = ρ a`, on the torus `(ℤ/L)^D` with `L ≥ 4` even, `D ≥ 1`, `SU(N)`, `N ≥ 2`, on the gauge-invariant states with `N L^D/2` quarks. The quarks are heavy in the sense that `M` is of the order of the electric energy `a` and well above `θ`, not in the sense of `M/a → ∞`. At `θ = 0` the vertices with the mass `-M` are full, the others empty, and there is no flux.

**Theorem** (`LGT.YangMills.exists_meson_band`, `Examples/MesonBand.lean`). Let `(N + 1)/(4N) < ρ < (3/2) C_F`. There are `x₀, K, g > 0`, which depend on `N`, `D` and `ρ` only (in Lean they are chosen after the invariant measure and the normalized generators, which are unique up to an orthogonal transformation), such that for `|β_p|, |t_e| ≤ θ ≤ x₀ a`

* the lowest energy `E_0` is simple, and `2 K x₀² ≤ min(g, 2ρ + C_F)`, so the band below is separated from `E_0` and from the other states by at least `g a/2`;
* exactly `D L^D` further eigenvalues, with multiplicity, one for each link, satisfy `|E - E_0 - (2M + a C_F)| ≤ K θ²/a`;
* every other energy is at least `E_0 + 2M + a C_F + g a`;
* the band has an orthonormal basis `Φ_e`, labelled by the links, in which `H` is a Hermitian matrix that differs from `(E_0 + 2M + a C_F) δ_{ee'}` by at most `K (θ²/a) e^{-dist(e,e')/4}`.

The couplings may be complex and different from link to link and from plaquette to plaquette.

*Proof.* 1. The unperturbed energies (`Examples/MesonStates.lean`). With `k` quarks on the empty sublattice there are `k` holes, and the energy is `2kM` and that of the flux.

| state | energy | above the mesons |
|---|---|---|
| a quark and a hole at the ends of a link with flux | `2M + a C_F` | |
| closed flux, at least four links | at least `4 a C_F` | `3 a C_F - 2M` |
| no flux, so at least `N` quarks on one vertex and `N` holes | at least `2NM` | `2(N-1)M - a C_F` |
| at least two quarks and flux | at least `4M + a C_F` | `2M` |
| one quark, one hole, at least two links with flux | at least `2M + 2a C_F` | `a C_F` |

The entries are the lower bounds that the proof uses. The first two differences are positive in the window of `ρ`. The lowest competitor is, for `N ≥ 3`, the pair of a baryon and an antibaryon, `2NM`, for `ρ ≤ (N+1)/(2N)`, then two quarks and two holes at the ends of one link, `4M + a (N+1)(N-2)/N`, for `ρ ≤ (N+1)/4`, then closed flux; for `N = 2` the first pair for `ρ ≤ 3/4`, then closed flux. On a torus of period four a flux line around the torus has the energy `4 a C_F` of a plaquette. That there are no other states uses the Gauss law on one link and its ends (`Models/YangMills/LinkSlice.lean`): no flux ends at an empty or full vertex, and with flux on one link, a quark and a hole at its ends there is one state only, since the commutant of `SU(N)` is the scalars (`Models/YangMills/MesonLink.lean`).

2. There is no first order: a hop changes the number of quarks on the empty sublattice by one, and a plaquette leaves flux on at least two links that carry none in the two mesons.

3. For a Hamiltonian above one pattern the band without a first order has the error of the second order, uniformly in the volume (`LGT.PatternGap.exists_band_of_first_order_eq_zero`, `Reduction/SilentBand.lean`, no gauge theory). The second order is quadratic in the couplings, so its bound for the largest admissible couplings gives one for all.

**Theorem** (`LGT.YangMills.exists_meson_flat_band`, `Examples/MesonFlatBand.lean`). Let in addition `B > 0`, `|t_e| = θ` for all links, with any phases, and `|β_p| ≤ B θ²/a`. The band has an orthonormal basis of eigenvectors `Φ_{k,μ}`, `k ∈ (ℤ/L)^D`, `μ = 0, …, D - 1`, with the energies

`E_0 + m + (θ²/ε) Σ_ν (2 + 2 cos (2π k_ν/L))` for `μ = 0`, and `E_0 + m` for `μ ≠ 0`, up to `K θ³/a²`,

with `ε = 2M + a C_F` and `m = ε + θ² [(2N + 4D - 4)/ε - 2(N-1)/σ]`, `σ = 2M + a (N+1)(N-3)/(2N)` (`LGT.YangMills.mesonMass`). `x₀`, `K`, `g` depend on `N`, `D`, `ρ` and `B` only. The numbers `k` are labels of the eigenvalues; that the eigenvectors are plane waves, up to the phases of the `t_e`, is not in the statement. For the translations that are symmetries see the next theorem.

*Proof.* The hopping matrix is the second order of perturbation theory up to `O(θ³/a²)`, with an exponential decay, uniformly in the volume (`Reduction/SilentBand.lean`). The second order is computed below; in Lean the norms are integers by `[h_e†, h_e] = n_y - n_x` (`Gauge/HoppingCommutator.lean`, `Examples/{HopParts,MesonHopping}.lean`), without integrals over the group, and the Casimir number of the antisymmetric tensors comes from the completeness relation (`Realization/AntisymmetricFlux.lean`). It is a polynomial of degree two in the couplings of the plaquettes and bounded for couplings up to `θ`, so for `|β_p| ≤ B θ²/a` they change it by `O(θ³/a²)` only (`Reduction/SecondFormAffine.lean`). The spectrum is in `Reduction/LineGraphBand.lean`.

**Corollary** (`LGT.YangMills.exists_meson_energies`, `Examples/MesonEnergies.lean`). On every torus the energies of one meson, measured from `E_0`, are within `K θ³/a²` of the interval `[m, m + 4 D θ²/ε]`, and every `λ` in the interval has one of them within `K θ³/a² + 4 π D θ²/(ε L)`, with the same `K` for all `L`. So up to `K θ³/a²` the limit points of these energies for `L → ∞` are the interval. This is a statement on finite volumes; the Hamiltonian of the infinite lattice is not constructed for fermions.

**The infinite lattice: what is missing.** The last step of a proof for the Hamiltonian of the infinite lattice is in Lean, without fermions or gauge theory in it (`Net/VacuumLimitSpectrum.lean`). Let the ground states and the dynamics of finite systems converge. A number `λ` at which the finite Hamiltonians, on subspaces that approximate the sector, are bounded below by `s > 0` in the sense `‖(K_i - λ) w‖ ≥ s ‖w‖` is not in the spectrum of the limit (`ManyBody.IsVacuumLimit.notMem_spectrumSet_restrict`). If the local vectors `X Ω_i` have a part `v_i` in a band with `‖(K_i - λ) v_i‖ ≤ s ‖v_i‖` and `‖v_i‖ ≥ c ‖X Ω_i‖`, there is a point of the spectrum of the limit within `s'` of `λ`, for every `s' > s/c` (`ManyBody.IsVacuumLimit.exists_mem_spectrumSet_restrict`). For the mesons `X` would be a finite combination of hops. The algebra of the even operators on infinitely many sites is in Lean as well (`LGT.ProductVacuum.stringNet`, `Reduction/ProductVacuum/InfiniteFermionNet.lean`): if the sites are numbered and the string of a site passes through the sites with a smaller number, every string is an operator on finitely many sites, the even operators of disjoint regions commute, and the propagation bounds hold. The hops and the plaquettes of an infinite lattice are operators of this algebra, a hop in the region of its link and the two ends (`LGT.YangMills.MatterSites.IsFermionMatter.stringCoupling_mem_stringRegion`, `Models/YangMills/StringTermLocality.lean`), and the terms of a part of the lattice, such as a torus with added links across its boundary, map the states of the part, extended by a configuration with even vertices, to the extensions of their images (`LGT.YangMills.MatterSites.IsFermionMatter.stringCoupling_extend`, `Examples/StringTermEmbedding.lean`). Missing are (1) the numbering of `ℤ^D` and the embedding of the tori for which the hypotheses of the last statement hold; (2) the convergence of the dynamics of the tori to that of the infinite lattice; (3) the convergence of the ground states: that distant terms change the ground state of a sector little, if the gap holds on the sector only, is in Lean (`LGT.norm_vectorFunctional_insert_sub_le_sector`, `Reduction/SectorPerturbation.lean`), its application to the mesons is not; (4) the wave packets of hops.

**Theorem** (`LGT.YangMills.exists_covariant_meson_band`, `Examples/MesonTranslation.lean`). In the same setting the band has an orthonormal basis `Φ_e`, labelled by the links, that the translations permute: for every vector `v` that leaves the masses and the couplings invariant there is a phase `λ_v` with `S_v Ψ_0 = λ_v Ψ_0`, `S_v Φ_e = λ_v Φ_{e+v}` and `t'_{e+v,e'+v} = t'_{ee'}` for the matrix `t'` of `H` in this basis, and `t'` is the matrix of the second order up to `K (θ³/a²) e^{-dist(e,e')/8}`. `S_v` is the permutation of the sites times the sign of the reordering of the fermions. The staggered mass allows only vectors `v` with an even sum of the components, and hopping amplitudes with staggered phases allow fewer.

*Proof.* The states `X_e Ψ_0`, with `X_e` the hop along `e` with the amplitude one, are permuted by the translations, and `⟨Φ⁰_e, X_{e'} Ψ_0⟩ = ζ √N δ_{ee'}` up to `K (θ/a) e^{-dist/4}`, `1/2 ≤ |ζ| ≤ 1`, for the basis `Φ⁰` of the first theorem. So their projections on the band can be orthonormalized without loss of the decay (`LGT.exists_covariant_band_basis`).

**The second order, on paper.** The symmetry group of the staggered mass contains only the translations by vectors with an even sum of the coordinates, so a unit cell has two vertices and `2D` links. The second order has more symmetry, as follows.

Orient every link from its end in `B`, the full vertices, to its end in `A`, and let `τ_e` be `t_e` or its complex conjugate, so that the hop that creates a meson on `e` is `τ_e h_e` with `h_e = Σ_{ab} ψ†_{x a} U_{ab} ψ_{y b}`, `x ∈ A`, `y ∈ B`. The meson on `e` is `|e⟩ = h_e |0⟩ / √N`; write `ε = 2M + a C_F`. The `h_e` commute with each other, and `h_e† h_e |0⟩ = N |0⟩`.

*From `|e'⟩` to `|e⟩`, `e ≠ e'`, by two hops.* The hops along other links leave flux behind, so there are two ways.

* First the meson on `e'` is annihilated, then the one on `e` is created. The state between has the energy `0`, and the contribution is `+ N τ_e τ̄_{e'} / ε`.
* First the meson on `e` is created, then the one on `e'` is annihilated. The state between has the energy `2ε`, and the contribution is `- τ_e τ̄_{e'} ‖h_e h_{e'} |0⟩‖² / (N ε)`.

If `e` and `e'` have no common vertex, then `‖h_e h_{e'} |0⟩‖² = N²` and the two cancel. If they have one common vertex, then `h_{e'}† h_{e'} = N - 1` on `h_e |0⟩`, since one of the `N` colours at the common vertex is taken, by a quark or by a hole, and `‖h_e h_{e'} |0⟩‖² = N (N - 1)`. **So a meson moves to the `2(2D - 1)` neighbouring links, with the amplitude `+ τ_e τ̄_{e'} / ε`, and nowhere else.** The amplitude does not depend on `N`.

*From `|e⟩` to `|e⟩`, minus the second order of the ground state, for `|t_e| = t`.* The meson is annihilated and created again, `+ N t²/ε`. The ground state has the fluctuation on the link `e` itself, `+ N t²/ε`, and on each of the `2(2D - 1)` neighbours the fluctuation loses one of `N` colours, `+ t²/ε`. A second quark and a second hole at the ends of `e` give `- 2(N-1) t² / (2M + a (N+1)(N-3)/(2N))`: the flux is in the antisymmetric tensors of second rank with the Casimir number `(N+1)(N-2)/N`, and the denominator is positive in the window of `ρ`.

*Plaquettes (on paper only; in Lean they are bounded, for `|β_p| ≤ B θ²/a`).* No product of one plaquette and one hop, and no product of two plaquettes, leads from a meson to one on another link. The second order of the plaquettes is diagonal, `O(β²/a)`. For the couplings of Kogut and Susskind, `a = g²/2`, `|β| = 1/(2g²) = 1/(4a)` and `t = 1/2` in units of the lattice spacing, so `|β| = t²/a`, and the contribution of the plaquettes is of the order `t⁴/a³`, smaller than `t²/a` by two orders of `t/a`.

**The bands.** For a vertex `v` let `b_v = Σ_{e ∋ v} τ_e |e⟩`. For `|t_e| = t` the hopping matrix is

`(1/ε) (Σ_v |b_v⟩⟨b_v| - 2 t²)`.

So it is at least `- 2 t²/ε`, with equality on the wave functions with `Σ_{e ∋ v} τ̄_e ψ_e = 0` at every vertex. The other eigenvalues are those of the matrix `⟨b_v, b_w⟩` on the vertices, which is `2D t²` for `v = w` and `|τ_e|² = t²` for neighbours: **the phases of the hopping amplitudes, such as the signs of staggered fermions, have no influence.** On the torus the eigenvalues in units of `t²/ε` are

* `- 2`, flat, `(D - 1) L^D` times, and
* `2D - 2 + 2 Σ_i cos k_i`, `k ∈ ((2π/L) ℤ)^D`, once for each `k`; the lowest value `- 2` is attained at `k = (π, …, π)` and touches the flat bands.

This is the known spectrum of the line graph of the lattice. **So for `D ≥ 2` the lightest meson has no definite momentum in the second order:** `D - 1` of `D` bands are flat, with states that are localized on a plaquette, with the wave functions `±1` around it up to the phases. Its mass is, as in the theorem,

`m = 2M + a C_F + t² [ (2N + 4D - 4)/ε - 2(N-1)/(2M + a (N+1)(N-3)/(2N)) ] + O(t³/a²)`.

The degeneracy is lifted in a higher order, which is not computed here. For `D = 1` there is no flat band, and the energy is lowest at `k = π` only.

*Check.* A program (not in the repository) that applies the hops with Jordan–Wigner signs to the states of the links, with random phases `t_e`, for `U(1)` and for `SU(2)`, on a ring of four links, on a tree with four links and on the `4 × 4` torus, gives the matrix above, diagonal included, up to `10⁻¹³`.

**The next order: computed by a program, not proved, and not in Lean.** Let `|t_e| = t` and `|β| = O(t²/a)`, so that `t⁴/a³` and `β t²/a²` are of the same order; the contribution of the order `β²/a` is diagonal and the same for all links. A program (not in the repository) computes the effective Hamiltonian of these orders, minus the energy of the ground state, on the `6 × 6` torus, for `U(1)` and `SU(2)` at the single mass `M = 0.7 a`. So the following is tested for `D = 2` and these two groups only.

* **The order `t⁴` does not lift the degeneracy.** Its matrix is a polynomial of degree two in the adjacency matrix of the line graph, up to `10⁻¹²`, so it is constant on the flat band.
* **The order `β t²` lifts it.** Up to a constant its only elements are hops between two links of a plaquette with a common vertex, with the amplitude `- b φ β τ_e τ̄_{e'}`, `b > 0`, times `t²/a²` and with the phases of the hops along the straight lines gauged away, where `φ = ± 1` is the sign of the product `t_1 t_2 t̄_3 t̄_4` of the amplitudes around a plaquette, taken the same for all plaquettes (`b = 0.836` for `SU(2)` in units `a = t = 1`; with staggered phases, `φ = -1`, the program was run for `U(1)` only and gives the opposite sign).

For such hops the energy in the flat band can be written down for every `D`. Let `x_μ = 2 + 2 cos k_μ`. On the wave functions `ψ` orthogonal to `(1 + e^{i k_μ})_μ` it is `b φ β Σ_μ x_μ |ψ_μ|²` (`2 b φ β x_1 x_2/(x_1 + x_2)` in `D = 2`, which agrees with the program). So

* for `φ β < 0` the lowest energy is at `k = 0`, with the value `- 4 b |β|`, and is `D - 1` times degenerate;
* for `φ β > 0` the lowest energy is `0`, attained at all `k` with a component `k_μ = π`: **a degeneracy remains**, on lines of momenta for `D = 2`. This is the case of staggered fermions, `φ = -1`, with the coupling `β = -1/(2g²)` of Kogut and Susskind.

**Not shown.** The order that lifts the degeneracy of the flat bands, so the momentum of the lightest meson for `D ≥ 2`. The second order for couplings `β_p` of the size `θ`. That the states `Φ_e` are close in norm to the states `X_e Ψ_0 / √N` created from the ground state; only the scalar products with the band are known. The Hamiltonian of the infinite lattice and its spectrum, and more than one species of quarks. The window excludes light quarks; at its lower end a baryon and an antibaryon become lighter than the mesons, at its upper end a glueball. Continuum limit: nothing.

**What is known.** Mesons at strong coupling are known as particles in the Euclidean formulation with a small hopping parameter: A. Francisco Neto, P. A. Faria da Veiga and M. O'Carroll, *Existence of mesons and mass splitting in strong coupling lattice quantum chromodynamics*, and by the same authors *Mesonic eightfold way from dynamics and confinement in strongly coupled lattice quantum chromodynamics*, J. Math. Phys. 49 (2008) 072301; only excerpts of the abstracts were seen, in a search. In the Hamiltonian formulation the hadron masses were computed in strong-coupling expansions by T. Banks, S. Raby, L. Susskind, J. Kogut, D. R. T. Jones, P. N. Scharbach and D. K. Sinclair, Phys. Rev. D 15 (1977) 1111, there for a doublet of massless quarks, again after excerpts of the abstract; the values above are not compared with that paper. Two web searches for a theorem on the Hamiltonian with uniform bounds found none; they were not exhaustive.
