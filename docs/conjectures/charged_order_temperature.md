# No order of charged operators at positive temperature in one and two dimensions

**Status, 2026-12-26.** Sections 1 to 3 are proved in Lean, on the standard axioms `propext`, `Classical.choice` and `Quot.sound`, without a cutoff of the links and at every coupling. Section 4 is not proved.

`H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

for a compact group of `N × N` matrices with fermions, `a_e ≥ 0`, gauge-invariant `M_v ≥ 0`, any `β_p`, `|t_e| ≤ t₀`. `ρ` is the Gibbs state on the gauge-invariant states of a finite lattice at the temperature `T = 1/β₀ > 0`.

## 1. Charged operators

**Theorem** (`LGT.YangMills.IsLinkBasis.norm_mean_le_of_weightedNumber`). If the bounded operator `O` raises `Σ_v φ_v n_v` by `c`, for real weights `φ`, then

`|ρ(O)| ≤ ‖O‖ exp (-c + 2 N t₀ β₀ Σ_{e = (x, y)} (cosh (φ_x - φ_y) - 1))`.

**On the torus.** Let `O` change the numbers of fermions only in two sets `W₀`, `W₁` of vertices at a distance at least `ℓ`, and raise the number in `W₁` by `q`. Then, uniformly in the size of the torus,

* `D = 1`: `|ρ(O)| ≤ ‖O‖ exp (-q² ℓ / (4 (8 N t₀ β₀ |W₀| + |q|)))` (`LGT.YangMills.IsLinkBasis.norm_charged_mean_le_one`);
* `D = 2`: `|ρ(O)| ≤ ‖O‖ (ℓ + 1)^{-η}`, `η = q² / (4 (32 N t₀ β₀ |W₀| + |q|))` (`LGT.YangMills.IsLinkBasis.norm_charged_mean_le_two`).

The electric and magnetic couplings and the masses do not enter. The general form, for any finite lattice whose shells grow at most linearly, is `LGT.YangMills.IsLinkBasis.norm_mean_le_of_shells`.

**Baryons.** For `B†_v = ψ†_{v,1} ⋯ ψ†_{v,N}` and `v ≠ w`, `|ρ(B†_v B_w)|` is at most `(|v - w| + 1)^{-N/(4 (32 t₀ β₀ + 1))}` for `D = 2` and `exp (-N |v - w| / (4 (8 t₀ β₀ + 1)))` for `D = 1` (`LGT.YangMills.IsLinkBasis.norm_baryon_correlation_le_two`, `..._one`). So there is no condensate of these baryons at `T > 0`.

*What the theorem says for a given group.* `O` may contain operators of the links; the string `ψ†_x U ⋯ U ψ_y` has `q = 1`. If `O` contains none and the gauge group contains the phases, as `U(1)` and `U(N)` do, then `ρ(O) = 0` by the Gauss law and the bound is empty.

## 2. The enlarged symmetry for two colours

Let the matrices be `2 × 2` of determinant one, the vertices have signs `ε_v = ±1` that alternate along the links, `t_e` real, and `M_v = 0`. Then

`P = Σ_v ε_v B†_v`, `B†_v = ψ†_{v,1} ψ†_{v,2}`,

commutes with every plaquette term and every hopping term (`LGT.YangMills.MatterSites.IsFermionMatter.commute_pairSum`), does not change the links, and preserves the gauge-invariant states, as does its adjoint (`LGT.YangMills.MatterSites.pairSum_mem_physicalSubspace`). The commutators with `P†` and with `n_v` close (`LGT.GaugeSystem.pairSum_commutator`): the `U(1)` of the number of fermions is part of an `SU(2)`, at every coupling.

*Reason.* For `g` of determinant one `g⁻¹` is the adjugate matrix, so `[ψ†_x U ψ_y, B†_y] = [ψ†_y U† ψ_x, B†_x]`, and the two terms cancel for opposite signs. A staggered mass is a component of a triplet and breaks the symmetry; a sum over directions with complex `t_e` breaks it as well, unless the phases can be removed.

**Consequence** (`LGT.YangMills.MatterSites.IsFermionMatter.hasSum_pairDensity`). The mean of the commutator of `P` with `B_v (n_w - 1)` vanishes in `ρ`, which gives, on every such lattice and at every coupling and temperature,

`ε_v ε_w ρ((n_v - 1)(n_w - 1)) = 2 ρ(B_v B†_w)` for `v ≠ w`

(in Lean the order of the factors is adjoint first, for all `v`, `w`).

## 3. No order of the staggered density for `SU(2)`, `D ≤ 2`

**Theorem** (`LGT.YangMills.exists_abs_staggered_correlation_le_specialUnitary_two`). For `SU(2)` with massless quarks on the torus `(ℤ/L)^D`, `L` even, `a > 0`, any `β_p`, real `t_e` with `|t_e| ≤ t₀`, and every `T > 0`, the Gibbs state on the gauge-invariant states exists, and the staggered density `s_v = (-1)^v (n_v - 1)` satisfies for `v ≠ w`

* `|⟨s_v s_w⟩| ≤ 2 (|v - w| + 1)^{-1/(64 t₀ β₀ + 2)}` for `D = 2`,
* `|⟨s_v s_w⟩| ≤ 2 exp (-|v - w| / (16 t₀ β₀ + 2))` for `D = 1`.

Signs of the real `t_e` do not matter, so the staggered phases of the fermions and the periodic and antiperiodic boundary conditions are included. The distance is `Σ_i |v_i - w_i|`.

## 4. What is not proved

* *`SU(N)`, `N ≥ 3`.* The staggered density is then not in a multiplet with charged operators, and the theorem of section 3 says nothing.
* *`D ≥ 3`.* The shells grow faster and the bound on the sum over the links is lost.
* *`T = 0`.* The exponents tend to zero. For `N = 2` a unique ground state is invariant under the `SU(2)` of section 2, and the identity of section 2 holds in it; with a gap uniform in the volume the usual clustering would exclude order. This is not in Lean.
* *A quasi-long-range phase.* The theorem allows a slow power law. For the `SU(2)` symmetry of section 2 exponential decay is expected at every `T > 0`, as in two-dimensional magnets with a non-abelian symmetry; this is not proved.
* The infinite volume is not constructed, and there is no statement on the continuum limit. The exponents are not optimized.

### 4.1 Two colours against three or more, `D = 2`

For `SU(N)`, `N ≥ 3`, on the torus `(ℤ/L)²` with `4 ∣ L`, the staggered hopping amplitudes of modulus `θ` with antiperiodic boundary conditions in both directions, one coefficient `β ≤ 0` of all plaquettes, `|β| ≤ K θ`, and `θ ≤ x₀ a`, the staggered density is ordered at low temperature: `⟨s_v s_w⟩ ≥ 1 - δ` for all `v`, `w` and `L ≥ L₀`, if `T ≤ j/y₀`, `j = θ²/(a C_F)` (`LGT.YangMills.IsQuarkLinkBasis.exists_staggered_order_of_nonpos`, by reflection positivity, `chiral_order_temperature.md`). For `SU(2)` with the same couplings section 3 excludes order at every `T > 0`. So for these couplings the difference between `N = 2` and `N ≥ 3` in two dimensions is a pair of theorems. For other couplings the order for `N ≥ 3` is not proved.

## 5. The proof

1. *Trace inequality.* `|Tr (e^{X + iY} O)| ≤ ‖O‖ Tr e^X` for self-adjoint `X`, `Y` (`Matrix.norm_trace_exp_add_I_smul_mul_le`).
2. *Complex rotation.* With `R = e^{Σ φ_v n_v}`, `R O R⁻¹ = e^c O`. The rotated hopping term is `cosh (δ) T_e` plus `i` times a self-adjoint operator, `δ = φ_x - φ_y`. The other terms commute with `R`.
3. *No cutoff.* The matrices on the finitely many configurations below a cutoff satisfy the bound with constants independent of the cutoff, and their means converge to that of the Gibbs state (`LGT.IsThermalFamily.norm_mean_le_of_shift`). The projection onto the gauge-invariant states commutes with `R`.
4. *The profile.* `φ = s H_{min (dist, ℓ)}` with `H_k = k` for `D = 1` and `H_k = 1 + 1/2 + ... + 1/k` for `D = 2`. The sum over the links is at most `s² A H_ℓ`; `s` is chosen last.

## 6. Relation to the literature

*Section 1* is the theorem of Koma and Tasaki, arXiv:cond-mat/9709068v1 (published in Phys. Rev. Lett. 68, 2348 (1992)), with the same method, for matter coupled to a gauge field. They treat Hubbard models in one and two dimensions, with an arbitrary interaction `V({n_{x,σ}})`, and cite O. A. McBryan and T. Spencer, Commun. Math. Phys. 53, 299 (1977), for the method, which was not opened here. The new points are only technical: links with infinitely many states, the Gauss law, and constants that do not see the gauge couplings.

*Section 2* is known in the Euclidean formulation. Hands, Kogut, Lombardo and Morrison, arXiv:hep-lat/9902034v1, state for staggered quarks of `SU(2)` that the symmetries of the massless action at zero chemical potential "are subsumed in a larger U(2) symmetry" (`su2.tex`, line 326); condensates of quark pairs and of the chiral density are then related. With the gauge field equal to one, `P` is the operator of the `η`-pairs of the Hubbard model, whose decay is a case in the theorem of Koma and Tasaki.

Web searches on 2026-12-26 for two-colour lattice gauge theory in the Hamiltonian formulation, its enlarged symmetry and theorems of Mermin–Wagner type found no statement of sections 2 and 3 for the Kogut–Susskind Hamiltonian. They were short, and no claim of priority is made.
