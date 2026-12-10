/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.DiracSea
import LGTLean.Models.Schwinger.Defs

/-!
# The Dirac sea of the lattice Schwinger model

On the open chain with sites `0, …, L`, the staggered mass of the lattice Schwinger model is
`μ Σ_n (-1)^n N_n`. For `μ ≠ 0` its states of energy `-μ #{n | n odd}` are exactly those with
the odd sites occupied, the even sites empty and any state of the links; every other energy is
larger by `μ k` with `k ≥ 1`. In the notation of the source, an even site occupied is a fermion
and an odd site empty an antifermion; the Dirac sea has neither, and with the background charges
`½(1 - (-1)^n)` of the Gauss law `eq:Gaussferm` it carries no charge.

Source: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, `eq:Hferm`, lines 243–248 (the
mass term `m Σ_n (-1)^n φ†_n φ_n`, sites `n = 0, …, N - 1`), `eq:Gaussferm`, lines 257–261, and
lines 293–294 (fermions on even sites, antifermions as holes on odd sites).

## Main definitions

* `LGT.Schwinger.staggering` — the sign `(-1)^n`.

## Main results

* `LGT.Schwinger.sea_staggering` — the Dirac sea occupies the odd sites.
* `LGT.Schwinger.sum_matterEmb_mass` — the mass term with masses `μ (-1)^n` is the staggered
  mass term.
* `LGT.Schwinger.staggeredMass_eq_smul_iff` — **the ground space of the mass term**.
-/

open scoped TensorProduct
open ManyBody Finset

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux HardCoreBoson DiracSea

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {Λ : Type*} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* G →* 𝕜ˣ) (u : Λ) {c : G →* 𝕜ˣ}
  (hc : χ (Multiplicative.ofAdd u) = c) {L : ℕ} (bg : Fin (L + 1) → ℤ)

/-- The staggering sign `(-1)^n` of the site `n`. Source: arXiv:1305.3765v2, `eq:Hferm`. -/
def staggering (L : ℕ) (n : Fin (L + 1)) : ℤˣ :=
  (-1) ^ (n : ℕ)

theorem staggering_eq_one_iff (n : Fin (L + 1)) : staggering L n = 1 ↔ Even (n : ℕ) := by
  rw [staggering, neg_one_pow_eq_one_iff_even (by decide)]

/-- **The Dirac sea occupies the odd sites.** -/
theorem sea_staggering :
    sea (staggering L) (fun _ ↦ false) (fun _ ↦ true) =
      fun n : Fin (L + 1) ↦ decide (Odd (n : ℕ)) := by
  funext n
  by_cases h : Even (n : ℕ)
  · simp [sea, (staggering_eq_one_iff n).mpr h, Nat.not_odd_iff_even.mpr h]
  · simp [sea, mt (staggering_eq_one_iff n).mp h, Nat.not_even_iff_odd.mp h]

/-- The Dirac sea holds one fermion on every odd site. -/
theorem seaNumber_staggering :
    seaNumber (staggering L) (fun _ ↦ 1) = #{n : Fin (L + 1) | Odd (n : ℕ)} := by
  rw [seaNumber, Finset.card_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : Even (n : ℕ)
  · simp [(staggering_eq_one_iff n).mpr h, Nat.not_odd_iff_even.mpr h]
  · simp [mt (staggering_eq_one_iff n).mp h, Nat.not_even_iff_odd.mp h]

/-- The mass term of `LGT.Schwinger.hamiltonian` with the masses `μ (-1)^n` is the staggered
mass term. -/
theorem sum_matterEmb_mass (μ : 𝕜) :
    ∑ n, (system χ u hc bg).matterEmb n ((μ * (-1) ^ (n : ℕ)) • number 𝕜) =
      (system χ u hc bg).staggeredMass (staggering L) (fun _ ↦ number 𝕜) μ := by
  rw [← FluxMatter.sum_matterEmb_smul_number]
  simp [staggering]

/-- **The ground space of the staggered mass of the Schwinger model**: for `μ ≠ 0` in
characteristic zero, the states of energy `-μ #{n | n odd}` are exactly `|sea⟩ ⊗ φ`, with the
odd sites occupied and the even sites empty; for `μ > 0` every other eigenvalue is larger
(`LGT.FluxMatter.staggeredMass_eigenvalue`). Source: arXiv:1305.3765v2, `eq:Hferm`, lines
243–248, and lines 293–294. -/
theorem staggeredMass_eq_smul_iff [CharZero 𝕜] {μ : 𝕜} (hμ : μ ≠ 0) (ψ : StateSpace 𝕜 Λ L) :
    (system χ u hc bg).staggeredMass (staggering L) (fun _ ↦ number 𝕜) μ ψ =
        (-(μ * (#{n : Fin (L + 1) | Odd (n : ℕ)} : 𝕜))) • ψ ↔
      ∃ φ, ψ = basisVec 𝕜 (fun n : Fin (L + 1) ↦ decide (Odd (n : ℕ))) ⊗ₜ φ := by
  rw [← seaNumber_staggering, ← sea_staggering]
  exact FluxMatter.staggeredMass_eq_smul_iff χ u hc (chain L) bg (staggering L) hμ ψ

end Schwinger

end LGT

end
