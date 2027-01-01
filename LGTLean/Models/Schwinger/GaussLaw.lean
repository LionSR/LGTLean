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

* `LGT.Schwinger.gaussLaw_comp_gaussEmbed`, `LGT.Schwinger.mem_range_gaussEmbed_of_gaussLaw` —
  **the states that satisfy the Gauss law are the range of `W`, for arbitrary matter**.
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

/-! ### The Gauss law for arbitrary matter -/

section General

variable {S H : Type*} [AddCommGroup H] [Module 𝕜 H] {Q : S → Fin (L + 1) → ℤ}
  (B : Module.Basis (S × (Fin L → ℤ)) 𝕜 H) {N : Fin L → Module.End 𝕜 H}
  {C : Fin (L + 1) → Module.End 𝕜 H}

/-- **The Gauss law on the range of `W`, for arbitrary matter**: the flux operator of a link minus
that of the link before it is the charge operator of the site between them, and at the first site
the flux operator is the charge operator. -/
theorem gaussLaw_comp_gaussEmbed (hN : ∀ e s l, N e (B (s, l)) = (l e : 𝕜) • B (s, l))
    (hC : ∀ v s l, C v (B (s, l)) = (Q s v : 𝕜) • B (s, l)) :
    (∀ e : Fin L, (e : ℕ) = 0 → (N e - C (Fin.castSucc e)) ∘ₗ
        gaussEmbed (𝕜 := 𝕜) (fun s l ↦ B (s, l)) Q (1 : ℤ) = 0) ∧
      ∀ e e' : Fin L, (e : ℕ) = (e' : ℕ) + 1 → (N e - N e' - C (Fin.castSucc e)) ∘ₗ
        gaussEmbed (𝕜 := 𝕜) (fun s l ↦ B (s, l)) Q (1 : ℤ) = 0 := by
  refine ⟨fun e h ↦ ?_, fun e e' h ↦ ?_⟩ <;> refine Finsupp.lhom_ext fun s a ↦ ?_
  · simp only [LinearMap.comp_apply, gaussEmbed_single, map_smul, LinearMap.sub_apply, hN, hC,
      LinearMap.zero_apply, zsmul_one, Int.cast_id]
    rw [gaussFlux_of_val_eq_zero _ e h, sub_self, smul_zero]
  · simp only [LinearMap.comp_apply, gaussEmbed_single, map_smul, LinearMap.sub_apply, hN, hC,
      LinearMap.zero_apply, zsmul_one, Int.cast_id]
    rw [gaussFlux_of_val_eq_succ _ e e' h, Int.cast_add, add_smul, add_sub_cancel_left, sub_self,
      smul_zero]

/-- **The states that satisfy the Gauss law are the range of `W`, for arbitrary matter**, over a
domain of characteristic zero. -/
theorem mem_range_gaussEmbed_of_gaussLaw [IsDomain 𝕜] [CharZero 𝕜]
    (hN : ∀ e s l, N e (B (s, l)) = (l e : 𝕜) • B (s, l))
    (hC : ∀ v s l, C v (B (s, l)) = (Q s v : 𝕜) • B (s, l)) (ψ : H)
    (hfirst : ∀ e : Fin L, (e : ℕ) = 0 → (N e - C (Fin.castSucc e)) ψ = 0)
    (hstep : ∀ e e' : Fin L, (e : ℕ) = (e' : ℕ) + 1 →
      (N e - N e' - C (Fin.castSucc e)) ψ = 0) :
    ψ ∈ LinearMap.range (gaussEmbed (𝕜 := 𝕜) (fun s l ↦ B (s, l)) Q (1 : ℤ)) := by
  have hsupp : ∀ p ∈ (B.repr ψ).support, p.2 = gaussFlux (Q p.1) := by
    intro p hp
    have hp0 : B.repr ψ p ≠ 0 := Finsupp.mem_support_iff.mp hp
    refine eq_gaussFlux_of_gaussLaw _ p.2 (fun e he ↦ ?_) (fun e e' he ↦ ?_)
    · have h := B.repr_apply_eq_mul_of_apply_eq_smul (N e - C (Fin.castSucc e))
        (fun q ↦ ((q.2 e - Q q.1 (Fin.castSucc e) : ℤ) : 𝕜)) (fun q ↦ by
          rw [LinearMap.sub_apply, hN, hC, ← sub_smul, Int.cast_sub]) ψ p
      rw [hfirst e he, map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp (h.resolve_right hp0))
    · have h := B.repr_apply_eq_mul_of_apply_eq_smul (N e - N e' - C (Fin.castSucc e))
        (fun q ↦ ((q.2 e - q.2 e' - Q q.1 (Fin.castSucc e) : ℤ) : 𝕜)) (fun q ↦ by
          rw [LinearMap.sub_apply, LinearMap.sub_apply, hN, hN, hC, ← sub_smul, ← sub_smul,
            Int.cast_sub, Int.cast_sub]) ψ p
      rw [hstep e e' he, map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h
      have h' := Int.cast_eq_zero.mp (h.resolve_right hp0)
      omega
  rw [← B.linearCombination_repr ψ, Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun p hp ↦
    Submodule.smul_mem _ _ ⟨Finsupp.single p.1 1, ?_⟩
  rw [gaussEmbed_single, one_smul]
  congr 1
  refine Prod.ext rfl ?_
  rw [hsupp p (Finsupp.mem_support_iff.mpr hp)]
  exact funext fun e ↦ by simp

end General

/-! ### Hard-core bosons -/

/-- The flux on the first link is the charge of the first site. -/
theorem flux_of_val_eq_zero (occ : Fin (L + 1) → Bool) (e : Fin L) (h : (e : ℕ) = 0) :
    flux bg occ e = charge bg occ (Fin.castSucc e) :=
  gaussFlux_of_val_eq_zero _ e h

/-- **The Gauss law for the flux of a configuration**: the flux on a link is the flux on the
previous link plus the charge of the site between them. -/
theorem flux_of_val_eq_succ (occ : Fin (L + 1) → Bool) (e e' : Fin L)
    (h : (e : ℕ) = (e' : ℕ) + 1) :
    flux bg occ e = flux bg occ e' + charge bg occ (Fin.castSucc e) :=
  gaussFlux_of_val_eq_succ _ e e' h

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

/-- The states `tensorBasis` used in `W` are the basis vectors of the product basis. -/
theorem embed_eq_gaussEmbed_basis :
    embed 𝕜 (1 : ℤ) bg = gaussEmbed (𝕜 := 𝕜) (fun occ l ↦ tensorBasisBasis 𝕜
      (fun _ : Fin (L + 1) ↦ Bool) (fun _ : Fin L ↦ ℤ) (occ, l)) (charge bg) (1 : ℤ) := by
  simp only [tensorBasisBasis_apply]
  rfl

theorem gaussLaw_comp_embed_all :
    (∀ e : Fin L, (e : ℕ) = 0 →
      (fluxOp c bg e - chargeOp c bg (Fin.castSucc e)) ∘ₗ embed 𝕜 (1 : ℤ) bg = 0) ∧
    ∀ e e' : Fin L, (e : ℕ) = (e' : ℕ) + 1 →
      (fluxOp c bg e - fluxOp c bg e' - chargeOp c bg (Fin.castSucc e)) ∘ₗ embed 𝕜 (1 : ℤ) bg =
        0 := by
  rw [embed_eq_gaussEmbed_basis]
  exact gaussLaw_comp_gaussEmbed (tensorBasisBasis 𝕜 (fun _ : Fin (L + 1) ↦ Bool)
      fun _ : Fin L ↦ ℤ) (N := fluxOp c bg) (C := chargeOp c bg) (Q := charge bg)
      (fun e occ l ↦ by rw [tensorBasisBasis_apply]; exact fluxOp_tensorBasis c bg e occ l)
      (fun v occ l ↦ by rw [tensorBasisBasis_apply]; exact chargeOp_tensorBasis c bg v occ l)

/-- **The Gauss law on the range of `W`**: for a link `e` and the link `e'` before it, the flux
on `e` minus the flux on `e'` is the charge of the site between them.
Source: arXiv:1305.3765v2, `eq:Gaussferm`, lines 257–261. -/
theorem gaussLaw_comp_embed (e e' : Fin L) (h : (e : ℕ) = (e' : ℕ) + 1) :
    (fluxOp c bg e - fluxOp c bg e' - chargeOp c bg (Fin.castSucc e)) ∘ₗ embed 𝕜 (1 : ℤ) bg =
      0 :=
  (gaussLaw_comp_embed_all c bg).2 e e' h

/-- **The Gauss law at the first site**: the flux on the first link is the charge of the first
site, which includes the boundary electric field. -/
theorem gaussLaw_first_comp_embed (e : Fin L) (h : (e : ℕ) = 0) :
    (fluxOp c bg e - chargeOp c bg (Fin.castSucc e)) ∘ₗ embed 𝕜 (1 : ℤ) bg = 0 :=
  (gaussLaw_comp_embed_all c bg).1 e h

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
  rw [embed_eq_gaussEmbed_basis]
  exact mem_range_gaussEmbed_of_gaussLaw (tensorBasisBasis 𝕜 (fun _ : Fin (L + 1) ↦ Bool)
    fun _ : Fin L ↦ ℤ) (fun e occ l ↦ by
      rw [tensorBasisBasis_apply]; exact fluxOp_tensorBasis c bg e occ l) (fun v occ l ↦ by
      rw [tensorBasisBasis_apply]; exact chargeOp_tensorBasis c bg v occ l) ψ hfirst hstep

end Schwinger

end LGT

end
