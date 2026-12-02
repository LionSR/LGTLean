/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.GaugeElimination

/-!
# The Gauss law of the lattice Schwinger model in generator form

For integer flux the Gauss law at a site is an equation between operators applied to a state:
the flux on the link leaving the site, minus the flux on the link entering it, equals the charge
of the site. The states in the range of the map `W` of the elimination of the gauge field
satisfy it at every site that has an outgoing link; at the first site, which has no incoming
link, the flux leaving it equals its charge, which includes the boundary electric field.

Source: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, `eq:Gaussferm`, lines 257–261:
`L_n - L_{n-1} = φ†_n φ_n - ½[1 - (-1)^n]`.

## Main definitions

* `LGT.Schwinger.fluxOp` — the flux of a link, as an operator on the states of the model.
* `LGT.Schwinger.chargeOp` — the charge of a site, as an operator.

## Main results

* `LGT.Schwinger.flux_of_val_eq_succ`, `LGT.Schwinger.flux_of_val_eq_zero` — the Gauss law for
  the flux determined by a configuration.
* `LGT.Schwinger.gaussLaw_comp_embed`, `LGT.Schwinger.gaussLaw_first_comp_embed` — **the Gauss
  law holds on the range of `W`**.
-/

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux HardCoreBoson ManyBody

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] (c : G →* 𝕜ˣ) {L : ℕ}
  (bg : Fin (L + 1) → ℤ)

/-- The flux on the first link is the charge of the first site. -/
theorem flux_of_val_eq_zero (occ : Fin (L + 1) → Bool) (e : Fin L) (h : (e : ℕ) = 0) :
    flux bg occ e = charge bg occ (Fin.castSucc e) := by
  have hI : Finset.Iic (Fin.castSucc e) = {Fin.castSucc e} := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_castSucc]
    omega
  rw [flux, hI, Finset.sum_singleton]

/-- **The Gauss law for the flux of a configuration**: the flux on a link is the flux on the
previous link plus the charge of the site between them. -/
theorem flux_of_val_eq_succ (occ : Fin (L + 1) → Bool) (e e' : Fin L)
    (h : (e : ℕ) = (e' : ℕ) + 1) :
    flux bg occ e = flux bg occ e' + charge bg occ (Fin.castSucc e) := by
  have hI : Finset.Iic (Fin.castSucc e) =
      insert (Fin.castSucc e) (Finset.Iic (Fin.castSucc e')) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_castSucc]
    omega
  have hnot : Fin.castSucc e ∉ Finset.Iic (Fin.castSucc e') := by
    simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc]
    omega
  rw [flux, hI, Finset.sum_insert hnot, flux, add_comm]

/-- The flux of the link `e` of the model with integer flux, as an operator. -/
def fluxOp (e : Fin L) : Module.End 𝕜 (StateSpace 𝕜 ℤ L) :=
  (system (integerPairing c) 1 (integerPairing_one c) bg).linkEmb e
    (fluxOperator fun l : ℤ ↦ (l : 𝕜))

/-- The charge of the site `v`, as an operator. -/
def chargeOp (v : Fin (L + 1)) : Module.End 𝕜 (StateSpace 𝕜 ℤ L) :=
  (system (integerPairing c) 1 (integerPairing_one c) bg).matterEmb v
    (diagEnd fun o ↦ (chargeOf (bg v) o : 𝕜))

theorem fluxOp_tensorBasis (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    fluxOp c bg e (tensorBasis 𝕜 occ l) = (l e : 𝕜) • tensorBasis 𝕜 occ l :=
  FluxMatter.fluxOperator_tensorBasis _ _ _ (chain L) bg e _ occ l

theorem chargeOp_tensorBasis (v : Fin (L + 1)) (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    chargeOp c bg v (tensorBasis 𝕜 occ l) = (charge bg occ v : 𝕜) • tensorBasis 𝕜 occ l := by
  have h := FluxMatter.matterEmb_tensorBasis (integerPairing c) 1 (integerPairing_one c)
    (chain L) bg v
    (diagEnd fun o ↦ (chargeOf (bg v) o : 𝕜)) occ l (occ v) (chargeOf (bg v) (occ v) : 𝕜)
    (by simp only [diagEnd_single, mul_one])
  rwa [Function.update_eq_self] at h

theorem fluxIn_one (occ : Fin (L + 1) → Bool) (e : Fin L) :
    fluxIn (1 : ℤ) bg occ e = flux bg occ e := by
  simp [fluxIn]

/-- **The Gauss law on the range of `W`**: for a link `e` and the link `e'` before it, the flux
on `e` minus the flux on `e'` is the charge of the site between them.
Source: arXiv:1305.3765v2, `eq:Gaussferm`, lines 257–261. -/
theorem gaussLaw_comp_embed (e e' : Fin L) (h : (e : ℕ) = (e' : ℕ) + 1) :
    (fluxOp c bg e - fluxOp c bg e' - chargeOp c bg (Fin.castSucc e)) ∘ₗ embed 𝕜 (1 : ℤ) bg =
      0 := by
  refine Finsupp.lhom_ext fun occ a ↦ ?_
  simp only [LinearMap.comp_apply, embed_single, map_smul, LinearMap.sub_apply,
    fluxOp_tensorBasis, chargeOp_tensorBasis, fluxIn_one, LinearMap.zero_apply]
  rw [flux_of_val_eq_succ bg occ e e' h, Int.cast_add, add_smul, add_sub_cancel_left, sub_self,
    smul_zero]

/-- **The Gauss law at the first site**: the flux on the first link is the charge of the first
site, which includes the boundary electric field. -/
theorem gaussLaw_first_comp_embed (e : Fin L) (h : (e : ℕ) = 0) :
    (fluxOp c bg e - chargeOp c bg (Fin.castSucc e)) ∘ₗ embed 𝕜 (1 : ℤ) bg = 0 := by
  refine Finsupp.lhom_ext fun occ a ↦ ?_
  simp only [LinearMap.comp_apply, embed_single, map_smul, LinearMap.sub_apply,
    fluxOp_tensorBasis, chargeOp_tensorBasis, fluxIn_one, LinearMap.zero_apply]
  rw [flux_of_val_eq_zero bg occ e h, sub_self, smul_zero]

end Schwinger

end LGT

end
