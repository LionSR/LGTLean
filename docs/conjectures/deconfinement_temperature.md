# Deconfinement at positive temperature in Hamiltonian lattice gauge theory

**Status, 2026-12-26: not finished.** Proved in Lean are theorems on a classical spin model with values in `SU(N)` (section 2). That the kernel of `e^{-s E²}` has the properties of a heat family is a paper argument (section 3), so there is **no theorem on deconfinement in Lean yet**.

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

## 3. What is missing

* **The heat kernel is a heat family.** Paper argument; in Lean only the invariance of the partial sums `Σ_{k ∈ F} e^{-s E_k} (b_k(u))* b_k(v)` and their value `Σ_{k ∈ F} e^{-s E_k}` on the diagonal (`LGT.RepFunctions.levelKernel_mul_left`, `LGT.RepFunctions.levelKernel_self`). The second moment is exact, `∫ p_s(u) (N - Re tr u) du = N (1 - e^{-s C_F})`. The second property is `d - Re χ(u) ≤ C ‖u - 1‖² C_λ d` with `x e^{-x} ≤ 1`. The third follows from the inequality of Nash type `p_{2s}(1) ≤ (C r²/s) p_s(1) + 2 / vol(r)` with `r² = ε s`, iterated from the bound `p_s(1) ≤ Z (1 + 1/s)^{2N²}`, which is in Lean (`LGT.RepFunctions.exists_sum_exp_casimir_le_pow`). Positivity: `e^{-s E²}` is the limit of `exp (-(s/ε²) (1 - A_ε))` with averages `A_ε` of translations.
* **The identification** of `Z_{xy}` with the partition function of static charges.
* **Low temperature.** For `s ≥ y₀` one has `K_s = 1 + O(e^{-s C_F})`, and `Z_{xy}/Z ≤ C e^{-c |x - y|}` in every dimension by the expansion in the links with `K_s ≠ 1`. Not in Lean.
* Together these would give a deconfinement transition of the strong-coupling Hamiltonian in every `D ≥ 2`, with `a/T` between `s₀` and `y₀`.
* **Plaquettes.** For `Z(g)` with a magnetic term `Z(g) ≥ 0` and the comparison with `Π K_s` are not proved. There is no statement on the continuum limit.

## 4. The proof of section 2

*Reflections.* `K = κ κᵀ` gives reflection positivity for reflections through the centres of links. These exchange the two sublattices of the torus. If the symbols of the spins (near the central element `z`, near another one, neither) are reversed on one sublattice, their law is reflection positive in the sense of `LGTLean/Net/TorusReflection.lean`, and the theorem of `LGTLean/Net/TorusPeierls.lean`, written for quarks, applies.

*Entropy.* `K_s(x, x) ≤ p_s(1) vol {u : ‖x u x⁻¹ u⁻¹ - 1‖ ≤ r} + sup_{‖u - 1‖ > r} p_s`. Near a central element all `u` contribute, away from the centre only those that nearly commute with `x`. The centralizer of a noncentral element has measure zero, because `SU(N)` has roots of every order (`LGT.TransferMatrix.measure_centralizer`, `LGT.TransferMatrix.exists_nearly_commuting_le`).

*The number of bad links.* One direction is integrated exactly, since `∫ K_s(x, y) dy = 1`. This is why `D ≥ 2` is enough: the remaining `D - 1` directions each give the small factor.

*No Gaussian bounds.* `p_s(u) ‖u - 1‖² ≤ C s p_{s/2}(1)` follows from `p_s = p_{s/2} * p_{s/2}` and the second moment.

## 5. Literature

The mapping to a spin model of the Polyakov loops and deconfinement at strong coupling are classical; no part of the physics is new. What was read:

* C. Borgs, E. Seiler, *Lattice Yang–Mills theory at nonzero temperature and the confinement problem*, Commun. Math. Phys. 91, 329 (1983): the abstract only. It announces "the existence of a weak coupling regime without confinement at nonzero temperature in three or more space dimensions" by infrared bounds, and a discussion of the Hamiltonian models of Kogut and Susskind.
* C. Borgs, *Confinement, deconfinement and freezing in lattice Yang–Mills theories with continuous time*, Commun. Math. Phys. 116, 309 (1988): **not read**; the page of the publisher was not available. By its title it concerns the Hamiltonian limit.

Whether the case `D = 2` is in these papers was not checked. No claim of priority is made.
