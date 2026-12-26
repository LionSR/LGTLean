# The degeneracy of the `ℤ_N` theory on the torus at weak coupling

**Status, 2026-12-26.** Proved in Lean, with constants: `LGT.AbelianDuality.exists_topological_degeneracy_torus` for `ℤ_N`, and `LGT.AbelianDuality.exists_degenerate_groundStates_torus` for every finite abelian group. The text below is the paper version, unrefereed, with a numerical check. It continues [topological_term_phase.md](topological_term_phase.md).

`H = -Σ_p (W_p + W_p†) - λ Σ_e (X_e + X_e†)` on the periodic `L × L'` lattice, `L, L' ≥ 2`, on the gauge-invariant states; `Δ_N = 2 - 2 cos(2π/N)`, `96 e |λ| ≤ Δ_N`.

## Statement

1. The 't Hooft loops along the two noncontractible dual cycles commute with `H` and split the gauge-invariant states into `N²` sectors `(χ₁, χ₂)`, `χ_i` characters of `ℤ_N`. In every sector the ground state `Ω_χ`
   is unique, and the other energies are at least `4 Δ_N / 3` above its energy `E_χ`.
2. Let `K` be an operator on a set `B` of links, and let there be a vertical and a horizontal noncontractible path, of total length `l`, at a distance of at least `r ≥ 1` from the `n` plaquettes that touch `B`.
   Then `|⟨Ω_χ, K Ω_χ⟩ - ⟨Ω_χ', K Ω_χ'⟩| ≤ C l (1 + n r) e^{-r/2} ‖K‖`. If `B` avoids a dual loop of each direction, `⟨Ω_χ, K Ω_χ'⟩ = 0` for `χ ≠ χ'`.
3. `|E_χ - E_χ'| ≤ C (1 + |λ|) L L' (L + L') (1 + r) e^{-r/2}` with `r = min(L, L')/2 - O(1)`.
4. So the lowest `N²` gauge-invariant energies, with multiplicity, lie in an interval of this length, and all others are at least `4 Δ_N / 3` minus this length above it.

The winding Wilson loops do not commute with `H`; they map one sector to another.

## Proof

**The constraint is no obstruction.** On the torus the product of all fluxes is one, so the dual model lives on the configurations of charge `Q(u) = Π_p u_p = 1` and not on all functions of the fluxes. Extend it to all functions by the
same formula. Every link is on two plaquettes with opposite orientation, so every dual term multiplies one flux by `h` and another one by `h⁻¹`, or does nothing, and conserves `Q`. The vacuum `u = 1` has `Q = 1`. The extended model is a weak
perturbation of a product vacuum, with the same constants as on the rectangle. Its unique ground state is neutral, so it is the ground state for `Q = 1`. A neutral configuration other than the vacuum
has at least two excited plaquettes, so the gap for `Q = 1` is twice the general one (in Lean: `LGT.ProductVacuum.IsWeakPerturbationL2.exists_isDressedVacuum`, with the fields `neutral` and `charge_gap`).

**The sectors.** Two configurations with the same fluxes and the same holonomies `w₁`, `w₂` along a horizontal path `γ₁` and a vertical path `γ₂` are gauge equivalent. The states of the sector `χ` are the functions
`χ₁(w₁) χ₂(w₂) f(Φ)`, `f` a function on `Q = 1`. On `f` the Hamiltonian is that of the trivial sector with a phase `χ_i(h^{±1})` at the terms on `γ_i`. The phases do not change the norms of the terms. This is 1.

**The path is arbitrary.** Another path `γ'` in the same class gives the same sector and a unitarily equivalent `f`, since `χ(w_γ) / χ(w_γ')` is a function of the fluxes between the two.

**Indistinguishability.** Take `γ₁`, `γ₂` at the distance `r` from `B`. `K` commutes with the multiplication by `χ₁(w₁) χ₂(w₂)`, so `⟨Ω_χ, K Ω_χ⟩` is the expectation value of one and the same operator, the compression of `K` to the functions of the
fluxes, in the ground state of the dual model with the phases of `χ`. Pass from `χ` to `χ'` by the terms on the paths, one after the other. Every model on the way is a weak perturbation of the product vacuum with the gap `2 Δ_N / 3` on all functions,
and every step is a change of one term far from `B`. So `ManyBody.norm_expectation_sub_le_of_chain` applies as in `LGT.ProductVacuum.norm_one_sub_mul_norm_expectation_le_of_twist`. The partial twists are not unitarily equivalent to the
model without a twist, and their energies differ by an amount that is not small; this does not matter, as only expectation values far from the paths are compared.
For `χ ≠ χ'` a 't Hooft loop that avoids `B` commutes with `K` and has different eigenvalues on `Ω_χ` and `Ω_χ'`. This is 2.

**The energies.** `E_χ` is the sum over the links and plaquettes of the expectation values of their terms, each an operator on at most four links, with norm at most `2 |λ|` or `2`. For each term choose the paths as far away as possible. This is 3. A sum
over the terms of the paths alone, which would give `L + L'` in place of `L L'`, is not obtained: it needs a continuous phase, and a continuous phase cannot be moved by a function of fluxes in `ℤ_N`. ∎

## Numerical check

Exact diagonalization of the dual model for `N = 2`, `Δ_2 = 4`, on `L × L'` plaquettes. The columns are the energies of the three other sectors above the lowest one, and the least gap within a sector.

| `λ` | `L × L'` | phase on the `L'` links that wind along `L'` | on the `L` links that wind along `L` | both | gap |
|---|---|---|---|---|---|
| `0.0153` | `3 × 3` | `1.6e-5` | `1.6e-5` | `3.2e-5` | `7.78` |
| `0.0153` | `4 × 3` | `2.1e-7` | `2.2e-5` | `2.2e-5` | `7.77` |
| `0.0153` | `5 × 3` | `2.8e-9` | `2.7e-5` | `2.7e-5` | `7.77` |
| `0.0153` | `4 × 4` | `2.7e-7` | `2.7e-7` | `5.5e-7` | `7.77` |
| `0.1` | `5 × 3` | `4.1e-5` | `7.9e-3` | `7.9e-3` | `6.42` |

The splitting falls exponentially in the length across the paths and grows in proportion to the other one. The first value `λ = 0.0153` is `Δ_2/(96 e)`. The gap is near `8`, two excited plaquettes, and above the bound `16/3`.

## Known results

The stability of the degeneracy of commuting code Hamiltonians with topological order is a theorem of arXiv:1001.0344v1 (Bravyi, Hastings, Michalakis), Theorem `thm:main`. The statement here is a special case in spirit, with an explicit range of
couplings and an elementary proof by duality. No novelty is claimed.

## Lean

In Lean the bound of 3 is `L L' (4 |λ| + 2) 8 (L + L') (1 + 5 r) e^{-r/2}` for `1 ≤ r ≤ min(⌊L/2⌋, ⌊L'/2⌋) - 2`, and that of 2 is `8 (L + L') (1 + n r) e^{-r/2} ‖K‖`. If the bound of 3 is less than `4 Δ_N / 3`, the
gauge-invariant eigenvectors with an energy less than `4 Δ_N / 3` above all `E_χ` span a space of dimension `N²`.

| Step | Declaration |
|---|---|
| Neutral ground state, double gap | `LGT.AbelianDuality.IsWeaklyCoupled.exists_ground_neutral` |
| Duality with a constraint and phases | `LGT.AbelianDuality.hilbertHamiltonian_phasedPullback`, `LGT.AbelianDuality.IsWeaklyCoupled.exists_isSectorGroundState` |
| Fluxes and windings on the torus | `LGT.AbelianDuality.exists_flux_torus_eq`, `LGT.AbelianDuality.exists_gaugeAct_of_flux_torus` |
| Change of the terms on a path | `LGT.ProductVacuum.norm_expectation_sub_le_of_change`, `LGT.AbelianDuality.norm_expectation_sub_le_of_phases` |
| Indistinguishability | `LGT.AbelianDuality.IsWeaklyCoupled.norm_expectation_sub_le_of_sectors`, `LGT.AbelianDuality.inner_eq_zero_of_sector` |
| Energies | `LGT.AbelianDuality.IsWeaklyCoupled.abs_energy_sub_le` |
| Count | `LGT.AbelianDuality.mem_span_or_le_of_sectors` |
