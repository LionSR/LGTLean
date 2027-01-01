/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.GaugeElimination

/-!
# The couplings of the lattice Schwinger model in the source

This file instantiates the lattice Schwinger model with the couplings of Bañuls, Cichy, Cirac
and Jansen, arXiv:1305.3765v2, and states the elimination of the gauge field in the form of
their `eq:H` (lines 279–285):

`x Σ_{n=0}^{N-2} (σ⁺_n σ⁻_{n+1} + σ⁻_n σ⁺_{n+1}) + (μ/2) Σ_{n=0}^{N-1} (1 + (-1)^n σᶻ_n)
  + Σ_{n=0}^{N-2} [ℓ + ½ Σ_{k=0}^{n} ((-1)^k + σᶻ_k)]²`.

With the occupation `N_k = ½(1 + σᶻ_k)`:

* `½((-1)^k + σᶻ_k) = N_k - (k mod 2)`, so the staggering is the background charge `k mod 2`,
  and the boundary field `ℓ` is a background charge `-ℓ` at the site `0`
  (`LGT.Schwinger.bccjBackground`, `LGT.Schwinger.flux_bccjBackground`);
* `(μ/2)(1 + (-1)^n σᶻ_n) = μ (-1)^n N_n + μ (n mod 2)`, so the mass coefficient of the number
  operator is `μ (-1)^n` (`LGT.Schwinger.bccjMass`), and the Hamiltonian of the source is the one
  here plus the constant `μ ⌊N/2⌋`;
* the electric coefficient is `1`.

**Local fix (link variable in `eq:Hspin`):** the source's intermediate Hamiltonian `eq:Hspin`
(lines 272–276) has no link variable in its hopping term while keeping the electric field
operators `L_n`. The Hamiltonian formalized here has the hopping term `σ⁺_n U_n σ⁻_{n+1}` and
its reverse, as in the source's `eq:Hferm`. See
`docs/paper-gaps/bccj13_schwinger_link_variable.tex`.

## Main definitions

* `LGT.Schwinger.bccjBackground` — the background charges of the source.
* `LGT.Schwinger.bccjMass` — its mass coefficients.

## Main results

* `LGT.Schwinger.flux_bccjBackground` — the flux of the Gauss law is the electric field
  `ℓ + ½ Σ_{k ≤ n} ((-1)^k + σᶻ_k)` of the source.
* `LGT.Schwinger.bccjHamiltonian_comp_embed` — the elimination of the gauge field with the
  couplings of the source.
-/

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {L : ℕ}

/-- The background charges of arXiv:1305.3765v2: the staggering offset `k mod 2` at the site
`k`, and the boundary electric field `ℓ`, on the link to the left of the first site, as the
background charge `-ℓ` at the site `0`. -/
def bccjBackground (ℓ : ℤ) : Fin (L + 1) → ℤ :=
  fun k ↦ (((k : ℕ) % 2 : ℕ) : ℤ) - if k = 0 then ℓ else 0

/-- The mass coefficients of arXiv:1305.3765v2: `μ (-1)^n` at the site `n`. -/
def bccjMass (μ : 𝕜) : Fin (L + 1) → 𝕜 :=
  fun n ↦ μ * (-1) ^ (n : ℕ)

/-- The flux that the Gauss law determines, with the background charges of the source, is its
electric field `L_n = ℓ + Σ_{k ≤ n} (N_k - (k mod 2))`, that is `ℓ + ½ Σ_{k ≤ n} ((-1)^k + σᶻ_k)`.
Source: arXiv:1305.3765v2, lines 279–285. -/
theorem flux_bccjBackground (ℓ : ℤ) (occ : Fin (L + 1) → Bool) (e : Fin L) :
    flux (bccjBackground ℓ) occ e =
      ℓ + ∑ k ∈ Finset.Iic (Fin.castSucc e),
        ((if occ k then 1 else 0) - (((k : ℕ) % 2 : ℕ) : ℤ)) := by
  have h0 : (0 : Fin (L + 1)) ∈ Finset.Iic (Fin.castSucc e) :=
    Finset.mem_Iic.mpr (Fin.zero_le _)
  have h : ∀ k : Fin (L + 1), charge (bccjBackground ℓ) occ k =
      ((if occ k then 1 else 0) - (((k : ℕ) % 2 : ℕ) : ℤ)) + if k = 0 then ℓ else 0 := by
    intro k
    simp only [charge, chargeOf, bccjBackground]
    ring
  rw [flux, gaussFlux, Finset.sum_congr rfl fun k _ ↦ h k, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  simp only [h0, ↓reduceIte]
  rw [add_comm]

/-- **Elimination of the gauge field with the couplings of arXiv:1305.3765v2.** The lattice
Schwinger model with integer flux, electric coefficient `1`, mass coefficients `μ (-1)^n`,
hopping amplitude `x` and boundary field `ℓ` acts on its Gauss-law states as the effective
Hamiltonian whose electric term is `Σ_n L_n²` with `L_n` the electric field of the source
(`LGT.Schwinger.flux_bccjBackground`). Up to the constant `μ ⌊N/2⌋` this is `eq:H` of the
source, lines 279–285. -/
theorem bccjHamiltonian_comp_embed (c : G →* 𝕜ˣ) (ℓ : ℤ) (x μ : 𝕜) :
    integerHamiltonian c (bccjBackground (L := L) ℓ) x 1 (bccjMass μ) ∘ₗ
        embed 𝕜 (1 : ℤ) (bccjBackground ℓ) =
      embed 𝕜 (1 : ℤ) (bccjBackground ℓ) ∘ₗ
        effectiveHamiltonian (1 : ℤ) (bccjBackground ℓ) x (fun l ↦ 1 * (l : 𝕜) ^ 2)
          (bccjMass μ) :=
  integerHamiltonian_comp_embed _ c x 1 _

end Schwinger

end LGT

end
