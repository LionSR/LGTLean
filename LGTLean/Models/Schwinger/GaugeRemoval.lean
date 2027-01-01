/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.GaussLaw
import LGTLean.Reduction.ControlledPermutation

/-!
# The unitary removing the gauge field of the lattice Schwinger model

On the open chain the Gauss law fixes every flux from the charges: the flux on the link `e` is
`Σ_{k ≤ e} Q_k`. The unitary `𝒲` that lowers the flux on every link by this amount, controlled
by the matter, sends the states satisfying the Gauss law to states with zero flux on every link:
the gauge field is factored out in a fixed state, and the matter keeps the amplitudes. On the
product basis, `𝒲 |occ⟩ ⊗ |l⟩ = |occ⟩ ⊗ |l - flux(occ)⟩`, a permutation of the product basis, so
`𝒲` is unitary. It transforms the electric field into `E_e + Σ_{k ≤ e} Q_k` and leaves the
matter unchanged, and the transformed Hamiltonian on the states with zero flux is the
Hamiltonian `H_eff` of the matter alone of `LGTLean.Models.Schwinger.GaugeElimination`.

Source: Zohar and Cirac, arXiv:1905.00652v2, `Wtrans` and lines 176–190:
`𝒲 = exp(i Σ_x φ(x) Σ_{y<x} Q(y))`, `𝒲 E(x) 𝒲† = E(x) - Σ_{y<x} Q(y)`, which vanishes on the
physical Hilbert space (open boundary conditions).

**Local fix (direction and range of the transformation `𝒲`):** with `U = e^{iφ}` raising the
electric field (lines 85–97), the printed `𝒲` raises the flux on the link `x` by `Σ_y Q(y)`, so
`𝒲 E 𝒲† = E - Σ Q` as printed, but then `𝒲 |ψ⟩` has twice the flux of `|ψ⟩` rather than none:
the transformation that satisfies `Wtrans` is the inverse `𝒲† = exp(-i Σ_x φ(x) Σ_y Q(y))`, for
which `𝒲† E 𝒲 = E - Σ Q` is the printed identity. Moreover the electric field `E(x)` of the link
leaving `x` is `Σ_{y ≤ x} Q(y)` by the Gauss law `D(x) = E(x) - E(x - 1) = Q(x)`, not
`Σ_{y < x} Q(y)`. Here `𝒲` (`LGT.Schwinger.gaugeRemoval`) lowers the flux on the link `e` by
`Σ_{k ≤ e} Q_k`, and the printed identity is `LGT.Schwinger.conj_symm_gaugeRemoval_fluxOp`. See
`docs/paper-gaps/zc19_gauge_removal_direction.tex`.

## Main definitions

* `LGT.Schwinger.gaugeRemoval` — the unitary `𝒲`.
* `LGT.Schwinger.embedZeroFlux` — the states of the matter with zero flux on every link.

## Main results

* `LGT.Schwinger.tensorPairing_gaugeRemoval` — `𝒲` is unitary.
* `LGT.Schwinger.gaugeRemoval_comp_embed` — **`Wtrans`**: `𝒲 W = W₀`, the Gauss-law states go
  to zero flux.
* `LGT.Schwinger.gaugeRemoval_mem_range_of_gaussLaw` — every state satisfying the Gauss law goes
  to a state with zero flux.
* `LGT.Schwinger.conj_symm_gaugeRemoval_fluxOp`, `LGT.Schwinger.conj_gaugeRemoval_fluxOp` — the
  transformation of the electric field, `𝒲† E_e 𝒲 = E_e - Σ_{k ≤ e} Q_k`.
* `LGT.Schwinger.conj_gaugeRemoval_chargeOp` — the charges are unchanged.
* `LGT.Schwinger.conj_gaugeRemoval_hamiltonian_comp_embedZeroFlux` — the transformed
  Hamiltonian on the states with zero flux is `H_eff`.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux HardCoreBoson FluxMatter

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {Λ : Type*} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* G →* 𝕜ˣ) (u : Λ) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {L : ℕ} (bg : Fin (L + 1) → ℤ)

variable (𝕜) in
/-- **The unitary removing the gauge field**: the flux on every link is lowered by the flux
`flux(occ)` that the Gauss law determines from the matter, `|occ⟩ ⊗ |l⟩ ↦ |occ⟩ ⊗ |l - flux(occ)⟩`.
This is `𝒲†` for the `𝒲` printed in the source. Source: arXiv:1905.00652v2, lines 184–190. -/
def gaugeRemoval : StateSpace 𝕜 Λ L ≃ₗ[𝕜] StateSpace 𝕜 Λ L :=
  tensorPerm 𝕜 (controlledLinkPerm (fun _ : Fin (L + 1) ↦ Bool) fun e occ ↦ fluxIn u bg occ e)

theorem gaugeRemoval_tensorBasis (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) :
    gaugeRemoval 𝕜 u bg (tensorBasis 𝕜 occ l) =
      tensorBasis 𝕜 occ (fun e ↦ l e - fluxIn u bg occ e) := by
  simp [gaugeRemoval]

/-- **`𝒲` is unitary**: it preserves the `ℓ²` pairing of the product basis. -/
theorem tensorPairing_gaugeRemoval [StarRing 𝕜] (φ ψ : StateSpace 𝕜 Λ L) :
    tensorPairing 𝕜 (gaugeRemoval 𝕜 u bg φ) (gaugeRemoval 𝕜 u bg ψ) = tensorPairing 𝕜 φ ψ :=
  tensorPairing_tensorPerm _ φ ψ

variable (𝕜 Λ L) in
/-- The states of the matter alone, with zero flux on every link: `|occ⟩ ↦ |occ⟩ ⊗ |0⟩`. -/
def embedZeroFlux : ((Fin (L + 1) → Bool) →₀ 𝕜) →ₗ[𝕜] StateSpace 𝕜 Λ L :=
  Finsupp.linearCombination 𝕜 fun occ ↦ tensorBasis 𝕜 occ (0 : Fin L → Λ)

@[simp]
theorem embedZeroFlux_single (occ : Fin (L + 1) → Bool) (a : 𝕜) :
    embedZeroFlux 𝕜 Λ L (Finsupp.single occ a) = a • tensorBasis 𝕜 occ (0 : Fin L → Λ) := by
  simp only [embedZeroFlux, Finsupp.linearCombination_single]

/-- **The gauge field is removed from the Gauss-law states** (`Wtrans`): `𝒲` sends the state
`|occ⟩ ⊗ |flux(occ)⟩` to `|occ⟩ ⊗ |0⟩`. Source: arXiv:1905.00652v2, `Wtrans`, lines 176–180. -/
theorem gaugeRemoval_comp_embed :
    (gaugeRemoval 𝕜 u bg).toLinearMap ∘ₗ embed 𝕜 u bg = embedZeroFlux 𝕜 Λ L := by
  refine Finsupp.lhom_ext fun occ a ↦ ?_
  simp only [LinearMap.comp_apply, embed_single, LinearEquiv.coe_toLinearMap, map_smul,
    gaugeRemoval_tensorBasis, sub_self, embedZeroFlux_single]
  rfl

/-- **Every state satisfying the Gauss law goes to a state with zero flux**: for integer flux
over a field of characteristic zero, a state satisfying the Gauss law at every site is sent by
`𝒲` into the states `|·⟩ ⊗ |0⟩`. Source: arXiv:1905.00652v2, `Wtrans`, lines 176–190. -/
theorem gaugeRemoval_mem_range_of_gaussLaw [IsDomain 𝕜] [CharZero 𝕜] (c : G →* 𝕜ˣ)
    (ψ : StateSpace 𝕜 ℤ L)
    (hfirst : ∀ e : Fin L, (e : ℕ) = 0 →
      (fluxOp c bg e - chargeOp c bg (Fin.castSucc e)) ψ = 0)
    (hstep : ∀ e e' : Fin L, (e : ℕ) = (e' : ℕ) + 1 →
      (fluxOp c bg e - fluxOp c bg e' - chargeOp c bg (Fin.castSucc e)) ψ = 0) :
    gaugeRemoval 𝕜 (1 : ℤ) bg ψ ∈ LinearMap.range (embedZeroFlux 𝕜 ℤ L) := by
  obtain ⟨φ, rfl⟩ := mem_range_embed_of_gaussLaw c bg ψ hfirst hstep
  exact ⟨φ, by rw [← gaugeRemoval_comp_embed]; rfl⟩

/-! ### The transformation of the operators -/

theorem fluxOp_eq_tensorDiag (c : G →* 𝕜ˣ) (e : Fin L) :
    fluxOp c bg e = tensorDiag 𝕜 fun p : (Fin (L + 1) → Bool) × (Fin L → ℤ) ↦ (p.2 e : 𝕜) :=
  eq_tensorDiag_of_tensorBasis _ _ fun occ l ↦ fluxOp_tensorBasis c bg e occ l

theorem chargeOp_eq_tensorDiag (c : G →* 𝕜ˣ) (v : Fin (L + 1)) :
    chargeOp c bg v =
      tensorDiag 𝕜 fun p : (Fin (L + 1) → Bool) × (Fin L → ℤ) ↦ (charge bg p.1 v : 𝕜) :=
  eq_tensorDiag_of_tensorBasis _ _ fun occ l ↦ chargeOp_tensorBasis c bg v occ l

/-- The flux of the Gauss law on the link `e`, `Σ_{k ≤ e} Q_k`, as an operator. -/
theorem sum_chargeOp_eq_tensorDiag (c : G →* 𝕜ˣ) (e : Fin L) :
    ∑ k ∈ Finset.Iic (Fin.castSucc e), chargeOp c bg k =
      tensorDiag 𝕜 fun p : (Fin (L + 1) → Bool) × (Fin L → ℤ) ↦ (flux bg p.1 e : 𝕜) :=
  eq_tensorDiag_of_tensorBasis _ _ fun occ l ↦ by
    simp only [LinearMap.sum_apply, chargeOp_tensorBasis, flux, gaussFlux,
      Int.cast_sum, Finset.sum_smul]

/-- **The transformation of the electric field, as printed** (lines 187–190): conjugating by
the inverse of `𝒲`, that is by the printed `𝒲`, gives `E_e - Σ_{k ≤ e} Q_k`, which vanishes on
the states satisfying the Gauss law (`LGT.Schwinger.gaussLaw_comp_embed`). -/
theorem conj_symm_gaugeRemoval_fluxOp (c : G →* 𝕜ˣ) (e : Fin L) :
    (gaugeRemoval 𝕜 (1 : ℤ) bg).symm.conj (fluxOp c bg e) =
      fluxOp c bg e - ∑ k ∈ Finset.Iic (Fin.castSucc e), chargeOp c bg k := by
  rw [fluxOp_eq_tensorDiag, gaugeRemoval, conj_symm_controlledLink_linkDiag (𝕜 := 𝕜)
    (fun e occ ↦ fluxIn (1 : ℤ) bg occ e) (fun l ↦ (l e : 𝕜)), sum_chargeOp_eq_tensorDiag]
  refine (eq_tensorDiag_of_tensorBasis _ _ fun occ l ↦ ?_).symm
  simp only [LinearMap.sub_apply, tensorDiag_tensorBasis, fluxIn_one, Int.cast_sub]
  module

/-- **The transformation of the electric field by `𝒲`**: `𝒲 E_e 𝒲† = E_e + Σ_{k ≤ e} Q_k`. -/
theorem conj_gaugeRemoval_fluxOp (c : G →* 𝕜ˣ) (e : Fin L) :
    (gaugeRemoval 𝕜 (1 : ℤ) bg).conj (fluxOp c bg e) =
      fluxOp c bg e + ∑ k ∈ Finset.Iic (Fin.castSucc e), chargeOp c bg k := by
  rw [fluxOp_eq_tensorDiag, gaugeRemoval, conj_controlledLink_linkDiag (𝕜 := 𝕜)
    (fun e occ ↦ fluxIn (1 : ℤ) bg occ e) (fun l ↦ (l e : 𝕜)), sum_chargeOp_eq_tensorDiag]
  refine (eq_tensorDiag_of_tensorBasis _ _ fun occ l ↦ ?_).symm
  simp only [LinearMap.add_apply, tensorDiag_tensorBasis, fluxIn_one, Int.cast_add, add_smul]

/-- **The charges are unchanged** by `𝒲`. -/
theorem conj_gaugeRemoval_chargeOp (c : G →* 𝕜ˣ) (v : Fin (L + 1)) :
    (gaugeRemoval 𝕜 (1 : ℤ) bg).conj (chargeOp c bg v) = chargeOp c bg v := by
  rw [chargeOp_eq_tensorDiag, gaugeRemoval]
  exact conj_controlledLink_matterDiag (𝕜 := 𝕜) _ fun occ ↦ (charge bg occ v : 𝕜)

/-- The electric field vanishes on the transformed states: `E_e 𝒲 W = 0`. -/
theorem fluxOp_comp_gaugeRemoval_comp_embed (c : G →* 𝕜ˣ) (e : Fin L) :
    fluxOp c bg e ∘ₗ (gaugeRemoval 𝕜 (1 : ℤ) bg).toLinearMap ∘ₗ embed 𝕜 (1 : ℤ) bg = 0 := by
  rw [gaugeRemoval_comp_embed]
  refine Finsupp.lhom_ext fun occ a ↦ ?_
  rw [LinearMap.comp_apply, embedZeroFlux_single, map_smul, fluxOp_tensorBasis]
  simp

/-- **The transformed Hamiltonian on the states with zero flux is the Hamiltonian of the matter
alone**: `𝒲 H 𝒲† W₀ = W₀ H_eff`, with the electric term the long-range interaction of the
charges. Source: arXiv:1905.00652v2, lines 176–190, and arXiv:1305.3765v2, `eq:H`. -/
theorem conj_gaugeRemoval_hamiltonian_comp_embedZeroFlux (x : 𝕜) (f : Λ → 𝕜)
    (m : Fin (L + 1) → 𝕜) :
    (gaugeRemoval 𝕜 u bg).conj (hamiltonian χ u hc bg x f m) ∘ₗ embedZeroFlux 𝕜 Λ L =
      embedZeroFlux 𝕜 Λ L ∘ₗ effectiveHamiltonian u bg x f m := by
  rw [← gaugeRemoval_comp_embed u bg]
  refine LinearMap.ext fun φ ↦ ?_
  have h := LinearMap.congr_fun (hamiltonian_comp_embed χ u hc bg x f m) φ
  simp only [LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at h ⊢
  rw [h]

end Schwinger

end LGT

end
