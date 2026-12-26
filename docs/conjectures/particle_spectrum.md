# The particle spectrum at strong coupling

Status: **the levels and the band of glueballs in Lean** (sections 1–3); the dispersion relation (section 4) is open. No novelty is claimed for the levels (section 5).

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

## 4. Open

Quarks: the lowest mesons, and the sector with one more baryon. With translation invariance: the band as a dispersion relation, an effective hopping of glueballs with decaying amplitudes, uniformly in the volume, and scattering. Continuum limit: nothing here applies, the coupling is strong and the lattice spacing fixed.

## 5. What is known

Yarotsky, arXiv:math-ph/0411042v1, treats `H₀ = Σ_x h_x` with `h_x ≥ 0` on single sites, possibly unbounded and on infinite-dimensional spaces, with a gap of at least one, and a perturbation by bounded terms `φ_x` of finite range. Theorem 1 there: if `sup ‖φ_x‖` is small, then for every finite volume `Spec(H_Λ - E_Λ) ⊂ ⋃_a {z : |z - a| ≤ c₂ sup ‖φ_x‖ a}`, `a ∈ Spec(H_{Λ,0})`, with `c₂` independent of the volume. This is the relative bound of section 1 for the spectrum as a set, uniformly in the volume, and it seems to apply to the pure gauge theory with the links as sites. Theorems 4 and 5 there treat, in infinite volume, a one-particle subspace with a real analytic dispersion relation, for an isolated non-degenerate eigenvalue of `h_x`, and the scattering of the particles.

What section 1 states beyond Theorem 1 is the comparison level by level, with multiplicity, and energies `h_b` that depend on more than one site. The glueballs are not covered by Theorem 4 there as it stands: a state of a single link with flux is not gauge invariant, and the particle of lowest energy lives on four links.

Bachmann, Dybalski and Naaijkens, *Lieb-Robinson bounds, Arveson spectrum and Haag-Ruelle scattering theory for gapped quantum spin systems*, construct scattering states for translation invariant gapped spin systems with single-particle states; only the abstract was read. The results on glueballs and hadrons at strong coupling in the Euclidean formulation (Schor; O'Carroll and coauthors) were not accessible and have not been compared.
