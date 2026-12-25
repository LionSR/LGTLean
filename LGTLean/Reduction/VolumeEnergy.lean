/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FiniteVolume

/-!
# The energy of a finite volume of an infinite lattice

Let `Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})` be the Hamiltonian of
`LGT.FluxTail.IsFinsuppFluxSystem` on an infinite set of links, with `φ(0) = 0` and `φ(b) > 0` for
`b ≠ 0`, and let `ψ` be a normalized ground state of the part `H_F` with the terms of a finite set
`F`.

* The energy of `ψ` is the sum of the mean values of the electric energies of finitely many links
  and of the terms in `F` (`LGT.FluxTail.IsFinsuppFluxSystem.energy_eq_sum`).
* If the links and terms of a finite system are embedded in those of the infinite one, and `F` is
  the image of its terms, then the energy of `ψ` is the least energy of the finite system
  (`LGT.FluxTail.IsFinsuppFluxSystem.energy_eq_groundEnergy`). The finite system may have links that
  belong to no term.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`. They are
elementary and the library's own.

## Main results

* `LGT.FluxTail.IsFinsuppFluxSystem.energy_eq_sum`,
  `LGT.FluxTail.IsFinsuppFluxSystem.energy_eq_groundEnergy` — **the energy of a finite volume**.
-/

open Finset
open scoped lp

noncomputable section

namespace LGT

namespace FluxTail

namespace IsFinsuppFluxSystem

variable {B E K : Type*} [AddCommGroup B] {𝓗 : HopData (E →₀ B) K} {φ : B → ℝ} {c : ℝ}
  {w : K → E →₀ B}

/-- The finite system on the links in `Y` with the terms in `F`. -/
private def restrict (𝓗 : HopData (E →₀ B) K) (φ : B → ℝ) (w : K → E →₀ B) (F : Finset K)
    (Y : Finset E) : HopData (Y → B) F where
  diag l := ∑ e, φ (l e)
  perm k := Equiv.addRight fun e : Y ↦ w k e
  coeff k _ := 𝓗.coeff k 0
  bound k := 𝓗.bound k
  norm_coeff_le k _ := 𝓗.norm_coeff_le k 0

variable (h : IsFinsuppFluxSystem 𝓗 φ c w)

include h

private theorem isFluxSystem_restrict (F : Finset K) (Y : Finset E) :
    IsFluxSystem (restrict 𝓗 φ w F Y) φ c fun (k : F) (e : Y) ↦ w k e where
  diag _ := rfl
  perm _ _ := rfl
  coeff k _ := h.coeff k 0

variable {𝔄 : ManyBody.LocalNet ℂ E (ℓ²(E →₀ B, ℂ) →L[ℂ] ℓ²(E →₀ B, ℂ))} {S : K → Finset E}
  {Φ : 𝔄.Interaction S} (hΦ : ∀ k, Φ.term k = hop 𝓗 k) (hφ : ∀ b, b ≠ 0 → 0 < φ b)
  (hφ0 : φ 0 = 0) {F : Finset K} {ψ : ℓ²(E →₀ B, ℂ)} (hψ : IsVolumeGroundState Φ 𝓗.diag F ψ)

include hΦ hφ hφ0 hψ

/-- A ground state of a finite volume vanishes on the configurations with a flux outside the links
of the volume. -/
theorem support_subset_of_ne_zero {Y : Finset E} (hY : ∀ k ∈ F, (w k).support ⊆ Y) {x : E →₀ B}
    (hx : ψ x ≠ 0) : x.support ⊆ Y := by
  classical
  obtain ⟨ψ₀, rfl, -, -⟩ := h.exists_eq_extendZero (h.isFluxSystem_restrict F Y) hY hΦ hφ hφ0 hψ
  by_contra h1
  exact hx (extendZero_of_notMem _ _ fun h2 ↦ h1 (mem_range_extendLinks.1 h2))

/-- **The energy of a ground state of a finite volume** is the sum of the mean values of the
electric energies of its links and of its terms. -/
theorem energy_eq_sum {Y : Finset E} (hY : ∀ k ∈ F, (w k).support ⊆ Y)
    (hs : ∀ e, Summable fun x : E →₀ B ↦ φ (x e) * ‖ψ x‖ ^ 2) :
    energy 𝓗.diag (Φ.hamiltonianOn F) ψ =
      ∑ e ∈ Y, ∑' x : E →₀ B, φ (x e) * ‖ψ x‖ ^ 2 +
        ∑ k ∈ F, (inner ℂ ψ (Φ.term k ψ)).re := by
  rw [energy, ManyBody.LocalNet.Interaction.hamiltonianOn, _root_.sum_apply, inner_sum,
    Complex.re_sum, ← Summable.tsum_finsetSum fun e _ ↦ hs e]
  congr 1
  refine tsum_congr fun x ↦ ?_
  by_cases hx : ψ x = 0
  · simp [hx]
  · rw [h.diag, Finsupp.sum_of_support_subset _ (h.support_subset_of_ne_zero hΦ hφ hφ0 hψ hY hx) _
      fun _ _ ↦ hφ0, sum_mul]

/-- **The energy of a finite volume is the least energy of the finite system.** Let a finite system
with the links `E₁`, the terms `K₁` and the shifts `w¹` be embedded in the infinite one by
`f : E₁ → E` and `κ : K₁ → K`, and let `F` be the image of `κ`. The ground states of `H_F` have the
least energy of the finite system. -/
theorem energy_eq_groundEnergy {E₁ K₁ : Type*} [Fintype E₁] [Fintype K₁]
    {𝓗₁ : HopData (E₁ → B) K₁} {w₁ : K₁ → E₁ → B} (h₁ : IsFluxSystem 𝓗₁ φ c w₁) (hc : 0 ≤ c)
    (f : E₁ ↪ E) (κ : K₁ ↪ K) (hw : ∀ k e, w (κ k) (f e) = w₁ k e)
    (hw0 : ∀ k e, e ∉ Set.range f → w (κ k) e = 0) (hF : F = univ.map κ) :
    energy 𝓗.diag (Φ.hamiltonianOn F) ψ = 𝓗₁.groundEnergy Set.univ := by
  classical
  subst hF
  set Y : Finset E := univ.map f with hYd
  have hY : ∀ k ∈ univ.map κ, (w k).support ⊆ Y := fun k hk e he ↦ by
    obtain ⟨k, -, rfl⟩ := mem_map.1 hk
    by_contra h1
    refine Finsupp.mem_support_iff.1 he (hw0 k e ?_)
    rintro ⟨e, rfl⟩
    exact h1 (mem_map_of_mem f (mem_univ e))
  have hφ' : ∀ b, 0 ≤ φ b := fun b ↦ by
    by_cases hb : b = 0
    · rw [hb, hφ0]
    · exact (hφ b hb).le
  have hr := h.isFluxSystem_restrict (univ.map κ) Y
  obtain ⟨ψ₀, rfl, h2, h3⟩ := h.exists_eq_extendZero hr hY hΦ hφ hφ0 hψ
  have h4 : Φ.hamiltonianOn (univ.map κ) = ∑ k ∈ univ.map κ, hop 𝓗 k :=
    Finset.sum_congr rfl fun k _ ↦ hΦ k
  rw [h4, h.energy_extendZero hr hY hφ0, energy_of_act_eq _ h3, h2, one_pow, mul_one]
  -- the two finite systems are the same up to the names of the links and terms
  have hb : IsBlockSystem (fun (k : univ.map κ) (e : Y) ↦ w k e) w₁
      (fun p : Unit × E₁ ↦ (⟨f p.2, mem_map_of_mem f (mem_univ _)⟩ : Y))
        fun p : Unit × K₁ ↦ (⟨κ p.2, mem_map_of_mem κ (mem_univ _)⟩ : univ.map κ) := by
    refine ⟨fun p p' hp ↦ Prod.ext rfl (f.injective (congrArg Subtype.val hp)),
      fun p p' hp ↦ Prod.ext rfl (κ.injective (congrArg Subtype.val hp)),
      fun _ k _ e ↦ ?_, fun _ k e he ↦ hw0 k e ?_⟩
    · simp only [ite_true]
      exact hw k e
    · rintro ⟨e', he'⟩
      exact he ⟨((), e'), Subtype.ext he'⟩
  have h5 := hr.groundEnergy_le_card_mul h₁ hb hc hφ' hφ0
  have h6 := hr.le_groundEnergy_of_blocks h₁ hb hc hφ'
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h5 h6
  rw [one_mul, Fintype.card_coe, card_map, card_univ, sub_self, mul_zero, sub_zero] at h6
  exact le_antisymm h5 h6

end IsFinsuppFluxSystem

end FluxTail

end LGT
