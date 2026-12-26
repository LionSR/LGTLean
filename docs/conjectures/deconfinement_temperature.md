# Deconfinement at positive temperature in Hamiltonian lattice gauge theory

**Status, 2026-12-26.** For the electric Hamiltonian `H = a Σ_e E_e²` of `SU(N)`, `N ≥ 2`, **without the magnetic term**, both phases are proved in Lean, without a cutoff, in every dimension `D ≥ 2` (`LGT.YangMills.exists_electric_transition`): linear confinement of static charges at low temperature, and a free energy bounded at every distance at high temperature. That there is one critical temperature is not proved. **With the magnetic term** `β Σ_p (tr U_p + h.c.)`, for every `a > 0` and `β ≤ 0`, the high temperature phase is proved (`LGT.YangMills.exists_deconfinement_temperature`, item 15). For `|β| ≤ x₀ a` linear confinement is proved for `|β|/ε₀ ≤ T ≤ a/y₀`, so both behaviours occur for the same couplings (`LGT.YangMills.exists_magnetic_transition`, items 19 and 20); it is not proved for `T → 0` at `β ≠ 0`.

For gauge groups that contain all phases, such as `U(N)`, there is no deconfinement of this kind in `D = 2`: `F` grows at least like the logarithm of the distance, at every temperature and every magnetic coupling (`LGT.YangMills.exists_unitary_no_deconfinement`, item 18).

## 1. The setting

Pure `SU(N)` theory on the torus `(ℤ/L)^D` with the Gauss law, first without plaquettes: `H = a Σ_e E_e²`. With the gauge transformations `Γ(g)`, `g ∈ SU(N)^V`,

`Z(g) = Tr e^{-H/T} Γ(g) = Π_e K_s(g_x, g_y)`, `s = a/T`, `K_s(x, y) = ∫ p_s(x u y⁻¹ u⁻¹) du`,

where `p_s = e^{-s E²}` is the heat kernel. With `Z = ∫ Z(g) dg`, a static quark at `x` and an antiquark at `y` have the free energy

`F(x, y) = -T log (Z_{xy} / Z)`, `Z_{xy} = ∫ tr g_x (tr g_y)* Z(g) dg`.

## 2. What is proved in Lean

1. **Kernel models** (`LGT.IsLinkKernel.kernel_order`). For a kernel `K = κ κᵀ ≥ 0` with `∫ K(x, y) dy = 1` on any probability space, the weight `Π K(g_x, g_y)` orders the spins on `(ℤ/L)^D`, `D ≥ 2`, `4 ∣ L`, uniformly in `L` and for all pairs of vertices, if `K` is small compared with `sup K` on links between different phases and the partition function is large enough.
2. **Loop kernels** (`LGT.TransferMatrix.IsHeatFamily.exists_polyakov_order`). Let `p_s` be a *heat family* on `SU(N)`: a semigroup of continuous probability densities that are class functions, invariant under inversion and largest at one, with

   * `∫ p_s(u) ‖u - 1‖² du ≤ C s`,
   * `p_s(1) - p_s(u) ≤ (C ‖u - 1‖² / s) p_{s/2}(1)`,
   * `p_s(1) · vol {‖u - 1‖ ≤ √s} ≤ C` for `s ≤ 1`.

   Then for every `ε > 0` there is `s₀` such that for `s ≤ s₀` and `L ≥ L₀(s)`, `4 ∣ L`, the mean of `Re tr g_x (tr g_y)*` in the model with the weight `Π K_s` is at least `N² (1 - ε)` for all `x`, `y`.

3. **The definitions for the gauge theory** (`LGTLean/Models/YangMills/LoopLaw.lean`), with plaquettes and without a cutoff: `Z(g) = Tr e^{-H/T} Γ(g)` (`LGT.YangMills.loopPartition`), `Z_{xy}` (`LGT.YangMills.staticPartition`) and `F(x, y)` (`LGT.YangMills.staticFreeEnergy`). `Z(g)` does not depend on the eigenvectors (`LGT.YangMills.loopPartition_eq`).
4. **Laws comparable with a kernel weight** (`LGT.IsReflectedLaw.law_order`). The first theorem also holds for a reflection positive weight `W` with `c₁^{|V|} Π K ≤ W ≤ c₂^{|V|} Π K`, with `c₂/c₁` in the condition. This is the form for `Z(g)` with plaquettes, if the two hypotheses are proved.

5. **The product formula** (`LGT.YangMills.loopPartition_electric`): `Tr e^{-H/T} Γ(g) = Π_e K_s(g_x, g_y)` for `H = Σ_e a_e E_e²`, without a cutoff, on every finite lattice and for every compact matrix group. Here `p_s(v) = k_s(v, 1)` with the kernel `k_s` of `e^{-s E²}`.
6. **Reflection positivity with plaquettes** (`LGT.YangMills.IsPureThermal.integral_loopPartition_nonneg`): `∫ Z(g) F(g) F(g ∘ ϑ)‾ dg ≥ 0` for `H = a Σ E² + β Σ (tr U_p + h.c.)` with one real `β ≤ 0`, matrices of determinant one, `L` even, at every temperature. With `Z ≥ 0` this gives the hypothesis `LGT.IsReflectedLaw` (`LGT.YangMills.IsPureThermal.isReflectedLaw`).

7. **The heat kernel is a heat family** (`LGT.TransferMatrix.isHeatFamily_heatDensity`): the hypotheses of item 2 hold for the kernel of `e^{-s E²}` on `SU(N)`.
8. **Deconfinement at high temperature** (`LGT.YangMills.exists_electric_deconfinement`, `LGT.YangMills.exists_staticFreeEnergy_electric_le`). For `H = a Σ_e E_e²` of `SU(N)`, `N ≥ 1`, on `(ℤ/L)^D`, `D ≥ 2`: for every `ε > 0` there is `s₀` such that for `a/T = s ≤ s₀` and `L ≥ L₀(s)`, `4 ∣ L`, one has `Z_{xy} ≥ N² (1 - ε) Z` and `F(x, y) ≤ -T log (N² (1 - ε))` for ALL vertices.
9. **Confinement at low temperature** (`LGT.YangMills.exists_norm_staticPartition_electric_le`). For `H = Σ_e a_e E_e²` of a compact matrix group that contains `ω 1` with `ω ≠ 1` and has the gap `c₀` of `E²` on a link, on every finite lattice with at most `k` links at a vertex: there is `C(k)` such that for `a_e/T ≥ s`, `C e^{-s c₀} ≤ 1`, one has `|Z_{xy}| ≤ 4 N² (C e^{-s c₀})^{|x-y|} Z`. For `SU(N)` on the torus and `Z_{xy} > 0` this is `F(x, y) ≥ (a c₀ - T log C) |x - y| - T log (4 N²)` (`LGT.YangMills.exists_le_staticFreeEnergy_electric`), with `c₀ = C_F` allowed. This is a lower bound of the string tension; that the tension is at most `a C_F` is not in Lean.
10. **Both phases** (`LGT.YangMills.exists_electric_transition`): existence of the Gibbs state, item 9 and item 8 with `ε = 1/2`, for `SU(N)`, `N ≥ 2`, `D ≥ 2`.
11. **Laws with a magnetic term, conditionally** (`LGT.TransferMatrix.IsHeatFamily.exists_polyakov_order_law`): item 2 for every reflection positive law `W` with `C₁^{L^D} Π K_s ≤ W ≤ C₂^{L^D} Π K_s`, `C₂ ≤ B C₁`, with `s₀` depending on `B`, but not on `W`.
12. **The integrals are traces over the states with the Gauss law** (`LGTLean/Examples/GaugeInvariantPartition.lean`), for every compact matrix group, every finite lattice and every temperature, with arbitrary plaquette couplings and without a cutoff. `Z = ∫ Z(g) dg = Σ_i e^{-ω'_i/T}` over an orthonormal eigenbasis of the gauge-invariant states (`LGT.YangMills.IsPureThermal.hasSum_exp_gaugeInvariant`). For `x ≠ y`, `Z_{xy} = Σ_j e^{-ω_j/T}` for the gauge-invariant states with a quark (`D`) at `x` and an antiquark (`g ↦ D(g⁻¹)ᵀ`) at `y` (`LGT.YangMills.IsPureThermal.hasSum_exp_quarkPair`). Such bases exist if the electric energy has a gap `c₀ > 0` on a link and all `a_e > 0` (`LGT.YangMills.IsLinkBasis.exists_isInvariantEigenbasis`). Hence `Z > 0`, `Z_{xy} > 0` if a path joins `x` and `y`, and `F(x, y) → E_{xy} - E_0` for `T → 0` on a fixed lattice (`LGT.YangMills.IsPureThermal.tendsto_staticFreeEnergy`). The case `x = y` is not covered.
13. **Both phases in terms of these energies** (`LGT.YangMills.exists_electric_deconfinement_gaugeInvariant`, `LGT.YangMills.exists_electric_confinement_gaugeInvariant`), for `H = a Σ_e E_e²` of `SU(N)` and `x ≠ y`. The condition `Z_{xy} > 0` of item 9 is not needed.
14. **`Z(g) ≥ 0`, and the comparison with the electric energy** (`LGT.YangMills.IsPureThermal.loopPartition_nonneg`, `LGT.YangMills.IsPureThermal.re_loopPartition_mem_Icc`). For every compact matrix group in a faithful representation, every finite lattice and couplings `β_p` of any phases, `e^{-M/T} Z_E(g) ≤ Z(g) ≤ e^{M/T} Z_E(g)`, `M = Σ_p 2 |β_p| N`.
15. **Deconfinement at high temperature with the magnetic term** (`LGT.YangMills.exists_magnetic_deconfinement`, `LGT.YangMills.exists_deconfinement_temperature`, `LGT.YangMills.exists_staticFreeEnergy_le`). For `H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)` of `SU(N)`, `N ≥ 1`, `a > 0`, on `(ℤ/L)^D`, `D ≥ 2`: for every `β ≤ 0`, of any size, and `ε > 0` there is `T₀` such that for `T ≥ T₀` and `L ≥ L₀(T)`, `4 ∣ L`, one has `Z_{xy} ≥ N² (1 - ε) Z` for ALL vertices. The condition is `a/T ≤ s₀(R)` and `|β|/T ≤ R`, with any `R`.
16. **Item 15 for the traces over the states with the Gauss law** (`LGT.YangMills.exists_magnetic_deconfinement_gaugeInvariant`), from items 12 and 15, for `x ≠ y`.

17. **The inequality of McBryan and Spencer for static charges** (`LGT.YangMills.IsPureThermal.norm_staticPartition_le_of_phases`). Let the group of `N × N` matrices contain all phases, as `U(1)` and `U(N)`. For `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)` with **any** couplings `β_p`, on any finite lattice, at every temperature and for every real function `θ` of the vertices, `|Z_{xy}| ≤ N² exp (-(θ_y - θ_x) + Σ_{v → w} 2N (θ_v - θ_w)² T/(3 a_e)) Z`. There is no matter; with quarks in the defining representation the charges are screened.
18. **No deconfinement for `U(N)` in `D ≤ 2`** (`LGT.YangMills.exists_unitary_no_deconfinement`, `LGT.YangMills.IsPureThermal.le_staticFreeEnergy_two`, `LGT.YangMills.IsPureThermal.norm_staticPartition_le_one`). For `N ≥ 1`, at every temperature and every `β_p`, uniformly in `L`: `F(x, y) ≥ (3a/(128N)) log (|x-y| + 1) - T log N²` in `D = 2`, and `|Z_{xy}| ≤ N² e^{-3a|x-y|/(32NT)} Z` in `D = 1`. In `D = 2` this is the contrast to item 15: for `SU(N)` the free energy is bounded at high temperature.
19. **Finite gauge groups** (`LGT.GroupElement.exists_transition`), with the link space `ℂ[G]`, `H = a Σ_e h_e`, `h = Σ_g w(g) (1 - Θ_g)`, `w ≥ 0` a class function that generates `G`, and a charge `D` in which the centre acts by numbers that are not all one: both phases for the same couplings, on the gauge-invariant states, for `D ≥ 2` space dimensions and charges at different vertices. Instances: `ℤ_N`, `N ≥ 2`, and the quaternion group `Q₈`. At high temperature every conjugacy class is a phase, and the noncentral ones are excluded by the volume. The energies `k²` on `ℤ_N`, `N ≥ 4`, do not satisfy `w ≥ 0`; for them only the low-temperature half is proved (`LGT.GroupElement.exists_confinement`). There is no magnetic term here. For irreducible `D` the condition on the centre is Schur's lemma (`LGT.GroupElement.exists_transition_of_isIrreducible`).
20. **Linear confinement in a window of temperatures, with the magnetic term** (`LGT.YangMills.exists_norm_staticPartition_window_le`). For a compact group of `N × N` matrices that contains `ω 1` with `ω ≠ 1` and has a gap of the electric energy of a link, on every finite lattice with at most `k` links and plaquettes at a vertex and for couplings of any phases: if `a_e/T ≥ y₀` and `|β_p|/T ≤ ε₀`, then `|Z_{xy}| ≤ C e^{-|x-y|} Z`. The constants do not depend on the size of the lattice.
21. **Both phases with the magnetic term** (`LGT.YangMills.exists_magnetic_transition`). For `SU(N)`, `N ≥ 2`, `D ≥ 2`, `β ≤ 0`, `|β| ≤ x₀ a`: linear confinement for `|β|/ε₀ ≤ T ≤ a/y₀` and every `L ≥ 2`, and `Z_{xy} ≥ (N²/2) Z` for `T ≥ a/s₀`, `L ≥ L₀(T)`, `4 ∣ L`, for the same couplings, in terms of the energies on the gauge-invariant states.
22. **Finite gauge groups with the magnetic term, high temperature** (`LGT.GroupElement.exists_magnetic_deconfinement_of_isIrreducible`). For `H = a Σ_e h_e + β Σ_p (tr U_p + h.c.)`, `β ≤ 0`, with `h` as in item 19 and the trace in the irreducible unitary representation `D` of the charge: for every `ε > 0` there are `s₀` and `L₀` such that `Z_{xy} ≥ N² (1 - ε) Z` for `a/T ≤ s₀`, `|β|/T ≤ s₀`, `L ≥ L₀`, `4 ∣ L` and all `x ≠ y`, on the gauge-invariant states. `det D = 1` is not needed. The low-temperature half with the magnetic term is not proved for finite groups.

## 3. What is missing

* **Low temperature with plaquettes.** Item 20 needs `T ≥ |β|/ε₀`. For `T → 0` at fixed `β ≠ 0` nothing is proved. `T₀(a, β)` in item 15 is a temperature in units of the couplings of the lattice, and no upper bound of it by a physical scale is known here: there is no statement on the continuum limit, in which `|β|/a → ∞`. For `β > 0` reflection positivity is not proved.
* **One transition.** Nothing is proved between `a/T = s₀` and `a/T = y₀`, and nothing on the order of the transition. The order of the limits is part of item 8: the size `L₀(s)` depends on the temperature, and `4 ∣ L`.
* **Groups that contain the phases, `D ≥ 3`.** Items 17 and 18 say nothing there: a compact abelian factor is expected to have a phase with a bounded `F` at high temperature. The logarithm in `D = 2` is only a lower bound; whether `F` grows linearly is not decided.

## 4. The proof of section 2

*Positivity of the heat kernel.* For `f ≥ 0` the function `v = (1 + c E²)⁻¹ f` minimizes `⟨w, (1 + c E²) w⟩ - 2 Re ⟨f, w⟩`. By the diamagnetic inequality of the library `|v|` has at most the energy of `v`, up to any small error, so `v = |v|`. The powers of these operators converge to `e^{-s E²}`.

*The bound `p_s(1) vol(B(√s)) ≤ C`.* With `Φ(s) = p_s(1) vol(B(ε √s))` the modulus of continuity and `∫ p_s = 1` give `Φ(s) ≤ 1 + θ Φ(s/2)`, with a small `θ` for small `ε`. The iteration converges, since `p_s(1) ≤ Z (1 + 1/s)^{2N²}`.

*The magnetic term.* For a faithful representation the states are functions of the links. `V + M`, `M - V` and `Γ(g)` map functions `≥ 0` to functions `≥ 0`, and by the diamagnetic inequality so do the resolvents of `H` and of `H_E`. The second resolvent identity gives `e^{-H/T} ≥ e^{-M/T} e^{-H_E/T}` and the bound from above in the order of the operators that preserve these functions, and a trace class operator that preserves them has a trace `≥ 0`. There are `D(D-1)/2` plaquettes for every vertex, so the comparison costs a factor for every vertex, as item 11 allows.

*The window with plaquettes.* At `x` put matter that is empty or has the charge of a quark, at `y` matter that is empty or has the charge of an antiquark. By the symmetry of the centre the correlation of "charge at `x`" and "no charge at `y`" is `-Z_{xy} Z / (Z + Z_{xy})²`. It decays exponentially by the expansion of [`thermal_disorder.md`](thermal_disorder.md), whose constants do not depend on the energies of the matter, and `|Z_{xy}| ≤ N² Z`.

*Low temperature.* `|K_e - 1| ≤ δ`. The weight of the links that meet the set of the spins reached so far, first `{x}`, is expanded in `K_e - 1`. The term without a factor vanishes by the symmetry of the centre, and every other term moves on by at most one link (`LGT.norm_integral_mul_prod_le`).

*Reflections.* `K = κ κᵀ` gives reflection positivity for reflections through the centres of links. These exchange the two sublattices of the torus. If the symbols of the spins (near the central element `z`, near another one, neither) are reversed on one sublattice, their law is reflection positive in the sense of `LGTLean/Net/TorusReflection.lean`, and the theorem of `LGTLean/Net/TorusPeierls.lean`, written for quarks, applies.

*Entropy.* `K_s(x, x) ≤ p_s(1) vol {u : ‖x u x⁻¹ u⁻¹ - 1‖ ≤ r} + sup_{‖u - 1‖ > r} p_s`. Near a central element all `u` contribute, away from the centre only those that nearly commute with `x`. The centralizer of a noncentral element has measure zero, because `SU(N)` has roots of every order (`LGT.TransferMatrix.measure_centralizer`, `LGT.TransferMatrix.exists_nearly_commuting_le`).

*The number of bad links.* One direction is integrated exactly, since `∫ K_s(x, y) dy = 1`. This is why `D ≥ 2` is enough: the remaining `D - 1` directions each give the small factor.

*No Gaussian bounds.* `p_s(u) ‖u - 1‖² ≤ C s p_{s/2}(1)` follows from `p_s = p_{s/2} * p_{s/2}` and the second moment.

*Groups with phases (items 17 and 18).* In the sector of the static charges `Σ_e (θ_v - θ_w) Q_e = θ_y - θ_x` for the abelian fluxes `Q_e`. So `H` differs there by a constant from `H'`, in which `Q_e` is replaced by `Q_e - c_e` in a part of the electric energy. Since `e^{-s κ (Q - c)²}` is a mean of the operators `e^{i t (Q - c)}`, and `e^{i t Q}` is a translation, `|e^{-t H'} f| ≤ e^{-t H} |f|` (`LGT.dominated_expOp`), and `|Tr (e^{-H'/T} Γ(g))| ≤ Tr (e^{-H/T} Γ(g))` (`LGT.YangMills.IsPureThermal.norm_twistedPartition_shift_le`). In `D = 2` one takes a logarithm of the distance for `θ`. The method is that of McBryan and Spencer, used for quantum systems by Koma and Tasaki (arXiv:cond-mat/9709068v1).

## 5. Literature

The mapping to a spin model of the Polyakov loops and deconfinement at strong coupling are classical; no part of the physics is new. What was read:

* C. Borgs, E. Seiler, *Lattice Yang–Mills theory at nonzero temperature and the confinement problem*, Commun. Math. Phys. 91, 329 (1983): the abstract only. It announces "the existence of a weak coupling regime without confinement at nonzero temperature in three or more space dimensions" by infrared bounds, and a discussion of the Hamiltonian models of Kogut and Susskind.
* C. Borgs, *Confinement, deconfinement and freezing in lattice Yang–Mills theories with continuous time*, Commun. Math. Phys. 116, 309 (1988): **not read**; the page of the publisher was not available. By its title it concerns the Hamiltonian limit.

Whether the case `D = 2` is in these papers was not checked. No claim of priority is made.
