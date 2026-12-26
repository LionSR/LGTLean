# The topological term of the `ℤ_N` theory at weak coupling, not only at the fixed point

**Status, 2026-12-26.** A paper note, unrefereed. Theorem 2 is in Lean, and so is Theorem 1 for every finite abelian group on every lattice on which each configuration of fluxes occurs and each configuration without flux is a pure gauge (`LGT.AbelianDuality.exists_groundState_information`). The open rectangle is such a lattice, and for the annulus of links around a box the theorem is stated for `ℤ_N` with all constants (`LGT.AbelianDuality.exists_groundState_information_rectangle`). Otherwise nothing here is in Lean unless a declaration is named. It continues
[gap_and_confinement.md](gap_and_confinement.md), where the bound `I(A:C|B) ≥ log N` is proved at the fixed point.

## Statement

On the open `m × n` rectangle let `H = -Σ_p (W_p + W_p†) - λ Σ_e (X_e + X_e†)` with the gauge group `ℤ_N`, on the gauge-invariant states. Put `Δ_N = 2 - 2 cos(2π/N)` and `ω = e^{2πi/N}`.

**Theorem 1 (paper).** There are `λ₀(N) > 0`, `C` and `ξ` such that the following holds for real `|λ| ≤ λ₀` and all `m`, `n`. The gauge-invariant ground state `Ω` is unique. Let `W` be a set of
vertices and `A`, `B`, `C` disjoint sets of links that contain the links between `W` and its complement. Let `γ` be a closed path that crosses the 't Hooft loop around `W` once in `C`, and otherwise
only in `A`. Let `r` be the distance from `γ` to `B` and to the plaquettes at which the part `T_C` of the 't Hooft loop ends. Then

`I(A:C|B) ≥ log N - C (|γ| (|B| + 1) e^{-r/ξ})^{1/2}`.

For an annulus in which `B` has two components `B₁`, `B₂`, such a `γ` of length `O(|∂B₁| + r)` is a loop around `B₁`. It exists if `B₁` and `B₂` have a distance of at least `2 r + O(1)`, and **one** of
them has a distance of at least `r + O(1)` from the boundary of the rectangle. The width of the annulus does not enter.

The theorem covers `|λ| ≤ Δ_N / (96 e)`, a neighbourhood of the fixed point whose size does not depend on the volume. It does not reach the phase transition, and nothing is proved for couplings between the two regimes.

**Theorem 2 (paper).** Let `Ω` be a gauge-invariant ground state with a gap `Δ` on the gauge-invariant states. Let the part `T_C(z)` of the 't Hooft loop have a nontrivial holonomy around `k` plaquettes only, those at
its ends (`k = 2` in the plane). Then `|⟨Ω, T_C(z) Ω⟩|² ≥ 1 - 4 k/Δ`, and every state with a charge `ω'` in `W` satisfies `|1 - ω'| (1 - 4 k/Δ)^{1/2} ≤ δ_AB + δ_BC`.
At strong coupling `Δ` is of the order of `λ`, uniformly in the volume, so every charge is seen in every annulus, with a constant that depends neither on the annulus nor on the volume.

One number tells the two regimes apart: `s(z) = ‖Tr_{AC}(T_C(z) |Ω⟩⟨Ω|)‖₁`, the largest `|⟨Ω, K T_C(z) Ω⟩|` over the operators `K` on `B` with `‖K‖ ≤ 1`. It is at most `C |γ| (|B| + 1) e^{-r/ξ}` at weak and at least `(1 - 8/Δ)^{1/2}` at strong coupling.
It is **not** shown that `I(A:C|B)` is small at strong coupling; `exists_visible_charge` goes from small `I` to visible charges, not back.

## Proof of Theorem 1

**Step 1, the gap.** The gauge-invariant states are the functions of the plaquette fluxes, `m n` independent variables in `ℤ_N`. Here `W_p` is diagonal, and `X_e` shifts the two fluxes at `e`, or one if `e` is on the
boundary. The first part of `H` has the product ground state without flux and the gap `Δ_N`. The second is a sum of terms of norm at most `2 |λ|` on at most two sites, at most four at a site.
`LGT.LocalCutoff.exists_isGappedGroundState_of_isWeakCoupling` applies for `|λ| < Δ_N / (96 e)` and gives a unique ground state with the gap `⅔ Δ_N`, for **all** functions of the fluxes. The phases of the terms do not matter.

**Step 2, the twist.** For `θ ∈ [0, 2π/N]` let `H_θ` be `H` with `X_e` replaced by `e^{±iθ} X_e` on the links of `γ`, the sign being the direction of `γ`. By step 1 it has the gap `⅔ Δ_N` for every `θ`. At `θ = 2π/N`
it is `W_γ H W_γ†`, `W_γ` the Wilson loop, and its ground state is `W_γ Ω`. Let `K` be any operator on `B`. Since `γ` avoids `B` and crosses `T_C` once, `W_γ† K T_C(z) W_γ = ω^{±z} K T_C(z)`, so

`(ω^{±z} - 1) ⟨K T_C(z)⟩_Ω = ⟨K T_C(z)⟩_{2π/N} - ⟨K T_C(z)⟩_0`.

**Step 3, local perturbations perturb locally** (in Lean: `ManyBody.norm_expectation_sub_le_of_chain`). Go from `θ = 0` to `2π/N` in `M` steps, each of which changes one link by a term of norm at most `δ/4`,
`δ` the gap; `M` is at most `|γ|` times a number that depends on `λ/δ` and `N`. Consider one step, from `H` to `H'`, with the ground states `Ω`, `Ω'` and energies `E`, `E'`. The overlap `|⟨Ω', Ω⟩|` is at least `1/2`.
Let `V` be the average of `u_t = e^{it(H'-E')} e^{-it(H-E)}` over `t` with a Gaussian of variance `h`. Its matrix elements between eigenvectors of `H'` and `H` are those of the identity times `e^{-h(x-y)²/2}`, `x`, `y` the
energies above the ground states. So `V Ω = ⟨Ω', Ω⟩ Ω'` and `V† Ω' = ⟨Ω, Ω'⟩ Ω` up to `e^{-hδ²/2}`. If an observable `A` commutes with `V` up to `η`, then

`⟨Ω', Ω⟩ (⟨Ω', A Ω'⟩ - ⟨Ω, A Ω⟩) = O(η + ‖A‖ e^{-hδ²/2})`.

The `u_t` are generated by the evolved difference `e^{itH}(H' - H)e^{-itH}`, so `η` is small if this commutes with `A` up to `C₀ e^{-r} e^{w|t|}`. With `h = r/(2wδ)` one step changes the expectation value by at most
`2 (4 ‖A‖ e^{-δr/(4w)} + C₀ r/(2w) e^{-r/2})`. No filter for the inverse of the gap and no derivative of the ground state is needed.

**Step 4, the commutator.** `T_C` has many links, and `γ` crosses it, so `A = K T_C(z)` is not local. But it commutes with every `X_e`, `e ∉ B`, and with every `W_p` for which `p` has no link in `B` and is not at an end of `T_C`.
The evolved `D_e(t)` is built from the terms of `H_θ` near `e`, up to an error `e^{-r}(e^{v|t|} - 1)`, so the usual bound holds with `r` the distance to the terms with which `A` does not commute (in Lean: `ManyBody.norm_lie_flow_le_of_commute`).

The bound has the number of the terms with which `A` does not commute as a factor, at most a multiple of `|B| + 1`.

Hence `|⟨K T_C(z)⟩| ≤ C |γ| (|B| + 1) ‖K‖ e^{-r/ξ}` for `z ≠ 0`, for all `K` on `B` at once, and `ManyBody.log_card_sub_le_conditionalMutualInformation` gives the claim. ∎

## Proof of Theorem 2

`T = T_C(z)` commutes with the electric energy and maps gauge-invariant states to such states. `T† H T - H` contains only the `k` plaquettes at the ends, each with norm at most `4`. So `T Ω` has an energy of at most `E₀ + 4 k`,
and the gap gives `Δ (1 - |⟨Ω, T Ω⟩|²) ≤ 4 k`. The lemma of section 2 of [gap_and_confinement.md](gap_and_confinement.md) with `‖Tr_{AC}(T ρ)‖₁ ≥ |⟨Ω, T Ω⟩|` gives the rest. ∎

The argument needs no strong coupling expansion and no locality.

**In Lean.** For every finite gauge group and lattice, from a gap: `LGT.GroupElement.exists_visible_charge_of_hasGroundStateGap`; at strong coupling on the torus of any size `L ≥ 4`, without a hypothesis on
the gap: `LGT.GroupElement.exists_visible_charge_torus`. For the `ℤ_N` theory on the open rectangle, the model and the regions of Theorem 1, `|⟨Ω, T_C(z) Ω⟩|² ≥ 1 - 4/(λ Δ_N) ≥ 1/2` for `λ Δ_N² ≥ 2 (Δ_N + 16)`: `LGT.AbelianDuality.exists_visible_charge_rectangle`. For a compact matrix group without a cutoff, from a gap: `LGT.YangMills.IsLinkBasis.norm_one_sub_mul_sqrt_le_of_gap`. There
the bound is `1 - |⟨Ω, T Ω⟩|² ≤ (2 Σ_{p ∈ R} ‖M_p‖ / Δ)²`, `R` the ends and `M_p` the energy of a plaquette, which is the better one for a large gap. It comes from
`(H - E₀) T Ω = Σ_{p ∈ R} [M_p, T] Ω` in place of the mean energy.

**In Lean, with constants.** Let every link be in at most `k ≥ 2` plaquettes and every plaquette have at most `D ≥ 2` links, and let `Σ_h |c(h)|` be the bound of the kinetic energy of a link, `2 |λ|` here.
If `2 e 2^{k/2} D (k+1) Σ_h |c(h)| ≤ Δ`, the gap is at least `Δ k/(k+1)`, and with `n` the number of the plaquettes that touch `B` or are at the ends of `T_C`, `|⟨K T_C(z)⟩| ≤ 8 |γ| (1 + n r) e^{-r/2} ‖K‖`.
For the square lattice this is `96 e |λ| ≤ Δ_N`. The number `|1 - ω^z|^{-1}` does not enter because for every `z ≠ 1` some character has `|1 - χ(z)| ≥ 1`.

For a box of `(l+1) × (h+1)` vertices, `B` the links at its bottom and its top, `A` and `C` those on its right and its left, `h ≥ 2 r`, and the distance `r + 1` from the left, the right and the upper boundary, the
theorem in Lean is `I(A:C|B) ≥ log N - 4 ((N-1) ε/2)^{1/2} log(e N)` with `ε = 16 (l+h+2r+3) (1 + 2(l+2) r) e^{-r/2}`.

## What changed against the first sketch

- **No factorization.** Clustering bounds `⟨K₁ σ K₂ σ'⟩` for products. For a general `K` on `B₁ ∪ B₂` a sum over products costs a factor that is exponential in the size of `B`, and the exponential decay in `r` does not repay it.
  The twist gives the bound for all `K` at once.
- **The boundary is harmless** unless both parts of `B` are near it. A loop `γ` away from the boundary does not see that a link there acts on one plaquette only.
- **No torus and no sectors are needed.** On the open rectangle the dual model has no constraint. For `N = 2` this duality is in Lean (`LGTLean/Examples/Z2Square/Duality.lean`).

**Numerical check** of the dual model for `N = 2` by exact diagonalization, a chain of `L` plaquettes, `B_i` the two plaquettes at each end, `K` neutral on each end, as all operators of links are.

| `λ`, chain | `s` for `L = 6, 8, 10, 12, 14` |
|---|---|
| `0.1` | `3e-4, 2e-6, 2e-8, 2e-10, 2e-12` |
| `0.1`, a boundary link at one end | the same within one percent |
| `0.1`, boundary links at both ends | `1e-2` for all `L` |

On the open `3 × 4` rectangle at `λ = 1, 2, 5, 20` the values of `|⟨Ω, T_C Ω⟩|²` are `0.879, 0.969, 0.995, 0.9997`, above the bounds `1 - 8/Δ`, which are `0.467, 0.746, 0.900, 0.975`.

## Known results

- That a local change of a gapped Hamiltonian changes the ground state locally is known; with exponential decay it is arXiv:1501.04571v2 (De Roeck, Schütz), Theorem `thm: main`, for a gap uniform along the path. Step 3 is such a statement for expectation values.
- The spectrum of a commuting code Hamiltonian with topological order is stable under weak perturbations: arXiv:1001.0344v1 (Bravyi, Hastings, Michalakis), Theorem `thm:main`. Step 1 is an easy special case by duality, for one lattice geometry.
- Lower bounds of the topological entropy for states obtained from fixed points by circuits: arXiv:2302.00689v2; from assumptions on anyons: arXiv:2408.04592v2.

Theorem 1 is what one expects from these. A short search found no statement of it for a Hamiltonian with explicit hypotheses; it was not exhaustive, and no novelty is claimed. The full expected value is `2 log N`; only half of it is obtained.

## Lean

| Step | Lean | Missing |
|---|---|---|
| Entropy from the bound of `⟨K T_C⟩` | `ManyBody.log_card_sub_le_conditionalMutualInformation` | |
| 1, duality as an isometry, for a finite abelian group | `LGT.AbelianDuality.hilbertHamiltonian_pullback` | |
| 1, gap | `LGT.ProductVacuum.exists_ground_twistHamiltonian` | |
| 2, twist | `LGT.ProductVacuum.norm_one_sub_mul_norm_expectation_le_of_twist`, `LGT.AbelianDuality.norm_one_sub_mul_norm_inner_le` | |
| 3, chain of steps | `ManyBody.norm_expectation_sub_le_of_chain` | |
| 4, commutator | `ManyBody.norm_lie_flow_le_of_commute` | |
| The open rectangle | `LGT.AbelianDuality.flux_rectangle_surjective`, `LGT.AbelianDuality.exists_gaugeAct_of_flux_rectangle_eq_one` | |
| Theorem 1, for all regions with a path `γ` | `LGT.AbelianDuality.exists_groundState_information` | |
| Theorem 1, for the annulus around a box | `LGT.AbelianDuality.exists_groundState_information_rectangle` | |
| Theorem 2 | `LGT.GroupElement.exists_visible_charge_of_hasGroundStateGap`, `LGT.AbelianDuality.exists_visible_charge_rectangle` | |
