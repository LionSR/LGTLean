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
* `LGT.Schwinger.mem_range_embed_of_gaussLaw` — **conversely, every state on which the Gauss
  law holds is in the range of `W`**.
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

/-- The Gauss-law operator at an interior site is diagonal on product basis states. -/
theorem gaussOp_tensorBasis (e e' : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    (fluxOp c bg e - fluxOp c bg e' - chargeOp c bg (Fin.castSucc e)) (tensorBasis 𝕜 occ l) =
      ((l e - l e' - charge bg occ (Fin.castSucc e) : ℤ) : 𝕜) • tensorBasis 𝕜 occ l := by
  simp only [LinearMap.sub_apply, fluxOp_tensorBasis, chargeOp_tensorBasis, Int.cast_sub]
  module

/-- The Gauss-law operator at the first site is diagonal on product basis states. -/
theorem gaussFirstOp_tensorBasis (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    (fluxOp c bg e - chargeOp c bg (Fin.castSucc e)) (tensorBasis 𝕜 occ l) =
      ((l e - charge bg occ (Fin.castSucc e) : ℤ) : 𝕜) • tensorBasis 𝕜 occ l := by
  simp only [LinearMap.sub_apply, fluxOp_tensorBasis, chargeOp_tensorBasis, Int.cast_sub]
  module

/-- A configuration of fluxes that satisfies the Gauss law at the first site and at every
interior site is the flux of the Gauss law. -/
theorem eq_flux_of_gaussLaw (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ)
    (hfirst : ∀ e : Fin L, (e : ℕ) = 0 → l e = charge bg occ (Fin.castSucc e))
    (hstep : ∀ e e' : Fin L, (e : ℕ) = (e' : ℕ) + 1 →
      l e = l e' + charge bg occ (Fin.castSucc e)) :
    l = flux bg occ := by
  have key : ∀ n (e : Fin L), (e : ℕ) = n → l e = flux bg occ e := by
    intro n
    induction n with
    | zero => exact fun e he ↦ by rw [hfirst e he, flux_of_val_eq_zero bg occ e he]
    | succ n ih =>
      intro e he
      have hn : n < L := by omega
      rw [hstep e ⟨n, hn⟩ he, ih ⟨n, hn⟩ rfl, flux_of_val_eq_succ bg occ e ⟨n, hn⟩ he]
  exact funext fun e ↦ key _ e rfl

/-- **The states that satisfy the Gauss law are the range of `W`.** Over a field of
characteristic zero, a state of the lattice Schwinger model with integer flux that satisfies the
Gauss law at the first site and at every interior site is the image under `W` of a state of the
matter alone. With `LGT.Schwinger.gaussLaw_comp_embed` and
`LGT.Schwinger.gaussLaw_first_comp_embed`, the range of `W` is exactly the subspace on which the
Gauss law holds. Source: arXiv:1305.3765v2, lines 277–296. -/
theorem mem_range_embed_of_gaussLaw [IsDomain 𝕜] [CharZero 𝕜] (ψ : StateSpace 𝕜 ℤ L)
    (hfirst : ∀ e : Fin L, (e : ℕ) = 0 →
      (fluxOp c bg e - chargeOp c bg (Fin.castSucc e)) ψ = 0)
    (hstep : ∀ e e' : Fin L, (e : ℕ) = (e' : ℕ) + 1 →
      (fluxOp c bg e - fluxOp c bg e' - chargeOp c bg (Fin.castSucc e)) ψ = 0) :
    ψ ∈ LinearMap.range (embed 𝕜 (1 : ℤ) bg) := by
  set b := tensorBasisBasis 𝕜 (fun _ : Fin (L + 1) ↦ Bool) (fun _ : Fin L ↦ ℤ)
  have hsupp : ∀ p ∈ (b.repr ψ).support, p.2 = flux bg p.1 := by
    intro p hp
    have hp0 : b.repr ψ p ≠ 0 := Finsupp.mem_support_iff.mp hp
    refine eq_flux_of_gaussLaw bg p.1 p.2 (fun e he ↦ ?_) (fun e e' he ↦ ?_)
    · have h := b.repr_apply_eq_mul_of_apply_eq_smul _ _
        (fun q ↦ by rw [tensorBasisBasis_apply]; exact gaussFirstOp_tensorBasis c bg e q.1 q.2)
        ψ p
      rw [hfirst e he, map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h
      have h' := h.resolve_right hp0
      rw [Int.cast_eq_zero, sub_eq_zero] at h'
      exact h'
    · have h := b.repr_apply_eq_mul_of_apply_eq_smul _ _
        (fun q ↦ by rw [tensorBasisBasis_apply]; exact gaussOp_tensorBasis c bg e e' q.1 q.2)
        ψ p
      rw [hstep e e' he, map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h
      have h' := h.resolve_right hp0
      rw [Int.cast_eq_zero] at h'
      omega
  rw [← b.linearCombination_repr ψ, Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun p hp ↦
    Submodule.smul_mem _ _ ⟨Finsupp.single p.1 1, ?_⟩
  rw [embed_single, one_smul, tensorBasisBasis_apply, hsupp p (Finsupp.mem_support_iff.mpr hp)]
  congr 1
  exact funext fun e ↦ fluxIn_one bg p.1 e

end Schwinger

end LGT

end
