# Correspondence: arXiv:1509.05386v3 (Abanin, De Roeck, Ho, Huveneers), arXiv:2007.00668v2 (Halimeh, Lang, Mildenberger, Jiang, Hauke)

Line numbers refer to `Papers/1509.05386/slowheating_nonperturbative_submitted.tex` and
`Papers/2007.00668/main.tex`, for arXiv:1910.03584v3 (Else, Ho, Dumitrescu) to
`Papers/1910.03584/qp_smooth_driving.tex` (fetch with `scripts/fetch_papers.py`).

The sites of 1509.05386 carry one number operator each. The Gauss laws of a gauge theory overlap in
space but commute; they fit the same theorem when the vertices are the sites of the net, and an
operator belongs to a region if it commutes with the Gauss laws outside (`LGT.gaussNet`).

| Source | Lean | Remarks |
|---|---|---|
| 1509.05386 lines 1256–1284, the commutator equation | `ManyBody.CommutatorSolution.periodic`, `.ofGap`; `.periodicNet`, `.gapNet` for `N` given in finite regions | also for a spectrum with a gap, with the optimal constant `π/(2Δ)` |
| `lem: main`, line 993 | `ManyBody.Potential.NormLE.conjPot_sub` | without the factor `1/κ'` |
| `thm: mainstatic`, line 795 | `ManyBody.LocalBlockSplitting.exists_unitaryOn`, for a finite system `ManyBody.CommutatorSolution.exists_unitary`; without an adjoint `ManyBody.LocalBlockSplitting.exists_unitsOn`; `ManyBody.LocalSplitting.localNorm_offDiagPot_le_exp`; in infinite volume `ManyBody.LocalBlockSplitting.exists_automorphism` | explicit constants; no logarithm in the exponent |
| the same for other weights than `e^{κ\|Z\|}` | `ManyBody.LocalBlockSplitting.exists_unitsOn_of_weight`, `.exists_unitsOn_of_card_le` | not in the source; power laws in the diameter for `k`-body terms without a loss of the exponent |
| `thm: conservation d`, line 823 | `ManyBody.CommutatorSolution.norm_flow_dressed_charge_sub_le`, `.norm_flow_dressed_effective_sub_le`, `ManyBody.LocalBlockSplitting.norm_flow_charge_sub_le` | |
| `thm: mainstatic` and `thm: conservation d` for a Hamiltonian given by its local terms | `ManyBody.exists_isEffectiveHamiltonian`, for diagonal `N` `ManyBody.exists_isEffectiveHamiltonian_diagonal` | the hypothesis is the strength `J` of the terms at a site; `D̂` is the sum of the resonant parts up to `(λ₁/λ) J` |
| 2007.00668 lines 199–239 and 252, the effective Hamiltonian of the protection | `LGT.IsGaussFamily.exists_isEffectiveHamiltonian_linear`, `.exists_isEffectiveHamiltonian_penalty`, `LGT.GaugeSystem.KogutSusskind.exists_isEffectiveHamiltonian` | explicit constants; `D̂_Z` commutes with every Gauss law that the coefficients separate on `Z` (`.commute_diag_of_separates`), and for the penalty preserves the gauge-invariant space (`.mul_diag_mul_eq_zero`), which the source does not state |
| line 838, local observables | `ManyBody.CommutatorSolution.exists_local_approx`, `.exists_dynamics_approx` | corrected: the constant grows like the volume of the light cone, `(2 + v\|t\|)^d` (`adhh15_local_observables.tex`), and no constant is independent of the volume: `ManyBody.exists_lt_norm_flow_sub_flow`; for local charges `ManyBody.LocalBlockSplitting.norm_flow_local_charge_sub_le` |
| line 650, the evolution of a drive | `ManyBody.exists_isEvolution`; in infinite volume `ManyBody.IsDynamicalDrive.hasPropagator`, `.propagator_sub_eq_integral` | bounded measurable drives, not necessarily periodic; the infinite system is not in the source |
| `thm: main`, line 686, driven systems | `ManyBody.PeriodicDrive.exists_dressing`, `.localNorm_remainderPot_le_exp`; in infinite volume `ManyBody.PeriodicDrive.exists_propagator_dressing`, for any primitive in time `ManyBody.LocalSplitting.IsTimePrimitive.exists_propagator_dressing` | explicit constants; no logarithm; the infinite system is not in the source; the integral equations of lines 650 and 694 lack the initial value `1` |
| `prop: slow heating`, line 722 | `ManyBody.PeriodicDrive.exists_slow_heating`, `.norm_conj_effective_sub_le`, `.norm_conj_mean_sub_le` | constant `(‖D‖+‖V‖)‖V‖` in place of `C‖D‖‖V‖`, which would vanish for `D = 0`; the bound at every time has twice the exponent, `2 (ln 2) ν / ν₀`, by the primitive of mean zero |
| `prop: local approx`, line 736 | `ManyBody.PeriodicDrive.exists_local_approx`, `.norm_conj_sub_flow_le`; in infinite volume `.exists_propagator_approx` | explicit light cone; also at times that are not multiples of the period |
| `eq: start lr`, line 1188 | `ManyBody.norm_lie_flow_le`, `ManyBody.coneSum_lrRate_le` | for `e^{-μ dist}` decay on any net |
| 2007.00668 lines 148–280, on lattice models | `LGT.FiniteGroupFermion.IsFermionSystem.penalty`, `.exists_linear_protection`, `LGT.TruncatedU1.penalty`, `.exists_linear_protection` | any finite group, any lattice; `U(1)` with a flux cutoff |
| the same for a compact group, abelian or not | `LGT.GaugeSystem.IsUnitaryFermionSystem.penalty`, `.exists_linear_protection`, `.exists_isEffectiveHamiltonian_penalty`, `.norm_conj_mul_proj_sub_le` | not in the source, whose generators commute; the projections `1 - P_v` in place of the generators; links with a cutoff |
| the second order on the gauge-invariant space | `LGT.IsGaussFamily.norm_conj_mul_proj_sub_le`, in general `ManyBody.exists_isSecondOrderEffectiveHamiltonian` | not in the source; the error is `2^{-n} 2J + (5/8) n (λ₁/λ)² J` per vertex |
| the same for `U(1)` with unbounded flux | `LGT.FluxMatter.exists_linear_protection`, `.exists_gaussLaw_violation_le`, `.mul_sum_norm_sq_gaussLaw_violation_le` | states of bounded flux, local perturbations with bounded change of the flux; `.gaussLaw_violation_of_resonance`: no threshold uniform in the flux (`truncated_u1_protection.tex`) |
| 2007.00668 lines 240–247, local observables | `LGT.IsGaussFamily.exists_local_approx` | with the light cone; the source quotes the uncorrected statement |
| 2007.00668 lines 256–262, size of the coefficients | `LGT.IsGaussFamily.exists_linear_protection_of_degree_le` | bounded independently of the volume |
| 2007.00668 lines 197–254, linear protection | `LGT.IsGaussFamily.linear_protection`, `.linear_violation_le`, `.linear_protection_of_coloring` | with separation on small regions in place of `eq:c_j` (`hlmjh20_compliant_sequences.tex`) |
| 2007.00668 `eq:c_j`, line 258 | `LGT.two_pow_card_le_of_compliant` | `2^L ≤ L max\|c\| + 1` |
| 2007.00668 line 280, two-body penalty | `LGT.IsGaussFamily.penalty_violation_le` | at all times, by conservation of the energy |
| 1910.03584 lines 1495–1546, several commuting charges | `ManyBody.IsChargeFamily.exists_unitaryOn`, `.norm_flow_charge_sub_le`, `.norm_flow_charge_sub_le_of_diophantine` | nonresonance of finite order suffices; the exponent `1/(γ+1)` of `eqn:nstar`; the correction at short times is `O(λ^{-1/(γ+1)})` instead of `O(1/λ)`; the condition in the theorem, line 2104, is printed with the inequality reversed |
| 1910.03584 lines 2100–2139, quasiperiodic drives | — | not formalized |
