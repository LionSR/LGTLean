/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianLocalOrder
import LGTLean.Examples.Z2Square.AbelianComparison
import LGTLean.Examples.Z2Square.TwoFieldOrder

/-!
# The second field of the general theorem for the group `ℤ₂`

The toric code in two fields, `κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`, is the
Hamiltonian `LGT.AbelianFields.twoFieldOperator` for the group `ℤ₂` with the couplings
`2κ, 2b, 2J, 2h` of the projections, up to the constant `(b + J + 2h) L²`.

* `LGT.Z2.linkFun_twoField_eq`: this identity.
* `LGT.Z2.hasFourLevels_iff`: so the two statements on the levels, `LGT.Z2.HasFourLevels` and
  `LGT.AbelianFields.HasLowLevels`, are equivalent, with the same constants.
* `LGT.Z2.exists_hasFourLevels_of_abelian`: what `LGT.AbelianFields.exists_twoFieldOrder` says about
  the levels of the toric code.

Neither theorem contains the other. `LGT.Z2.exists_uniformTwoFieldOrder` and
`LGT.Z2.exists_twoFieldOrder_rectangle` cover both signs of `h`, the second one with one `h₀` for
all `|κ| ≤ κ₀` but with constants in the bounds that may depend on the point; the general theorem
has one set of constants for all `0 < κ ≤ κ'`, for `h ≥ 0`.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianPotts AbelianFields

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

/-- **The two Hamiltonians differ by a constant.** -/
theorem linkFun_twoField_eq (κ b J h : ℝ) (φ : 𝓗) :
    linkFun (twoFieldHamiltonian L κ b J h φ) =
      twoFieldOperator ℤˣ L (2 * κ) (2 * b) (2 * J) (2 * h) (linkFun φ) -
        (((b + J + 2 * h) * L ^ 2 : ℝ) : ℂ) • linkFun φ := by
  have hc : (Fintype.card ℤˣ : ℂ) = 2 := by norm_num [show Fintype.card ℤˣ = 2 from rfl]
  have h4 : (Fintype.card (TorusLink L L) : ℂ) = 2 * L ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast
    ring
  have h5 : (Fintype.card (ZMod L × ZMod L) : ℂ) = L ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  funext g
  have h1 : linkFun (twoFieldHamiltonian L κ b J h φ) g =
      linkFun ((couplings (L := L) κ b).interaction.hamiltonian φ) g -
        J * ∑ v, linkFun (starOperator L v φ) g - h * ∑ e, linkFun (linkZ L e φ) g := by
    simp only [linkFun, twoFieldHamiltonian, toricCodeFieldHamiltonian, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, map_sub, map_smul, map_sum, Finsupp.sub_apply,
      Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
  have h2 : ∀ v : ZMod L × ZMod L, linkFun φ g - (2 : ℂ)⁻¹ * ∑ x : ℤˣ,
      linkFun φ (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) g) =
        2⁻¹ * (linkFun φ g - linkFun (starOperator L v φ) g) := fun v ↦ by
    have h6 : (univ : Finset ℤˣ) = {1, -1} := by decide
    rw [h6, sum_pair (by decide), linkFun_starOperator, Pi.mulSingle_one, gaugeAct_one,
      rectangularTorus_self]
    ring
  have h3 : ∀ e : TorusLink L L, linkFun φ g - (if g e = 1 then linkFun φ g else 0) =
      2⁻¹ * (linkFun φ g - linkFun (linkZ L e φ) g) := fun e ↦ by
    rw [linkFun_linkZ]
    rcases Int.units_eq_one_or (g e) with h6 | h6 <;> rw [h6]
    · simp
    · rw [ite_eq_right (by decide)]
      push_cast
      ring
  have h7 : linkFun ((couplings (L := L) κ b).interaction.hamiltonian φ) g = _ :=
    congrFun (linkFun_couplings κ b φ) g
  rw [h1, h7, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, twoFieldOperator,
    gaugeHamiltonian, hc]
  simp only [h2, h3, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h4, h5,
    smul_eq_mul]
  push_cast
  ring

/-- **The two statements on the levels are equivalent.** -/
theorem hasFourLevels_iff {κ b J h C c g : ℝ} : HasFourLevels L κ b J h C c g ↔
    HasLowLevels ℤˣ L (2 * κ) (2 * b) (2 * J) (2 * h) C c g := by
  set K : ℝ := (b + J + 2 * h) * L ^ 2 with hK
  let F : 𝓗 ≃ₗ[ℂ] ((ZMod L × ZMod L) × Bool → ℤˣ) → ℂ :=
    LinearEquiv.ofBijective linkFunHom ⟨linkFun_injective, linkFun_surjective⟩
  have hF : ∀ φ, F φ = linkFun φ := fun _ ↦ rfl
  have key : ∀ (φ : 𝓗) (z : ℂ), twoFieldHamiltonian L κ b J h φ = z • φ ↔
      twoFieldOperator ℤˣ L (2 * κ) (2 * b) (2 * J) (2 * h) (F φ) = (z + K) • F φ := fun φ z ↦ by
    rw [← F.injective.eq_iff, hF, linkFun_twoField_eq, map_smul, ← hF, add_smul, sub_eq_iff_eq_add]
  have hspan : ∀ (ψ : Fin 4 → 𝓗) (φ : 𝓗), F φ ∈ Submodule.span ℂ (Set.range fun i ↦ F (ψ i)) ↔
      φ ∈ Submodule.span ℂ (Set.range ψ) := fun ψ φ ↦ by
    have h1 : (Set.range fun i ↦ F (ψ i)) = F.toLinearMap '' Set.range ψ := by
      rw [← Set.range_comp]; rfl
    rw [h1, Submodule.span_image]
    exact ⟨fun ⟨φ', h2, h3⟩ ↦ F.injective h3 ▸ h2, fun h ↦ ⟨φ, h, rfl⟩⟩
  constructor
  · rintro ⟨E₀, E, ψ, h1, h2, h3⟩
    refine ⟨E₀ + K, fun i : Fin 4 ↦ E i + K, fun i : Fin 4 ↦ F (ψ i),
      h1.map' F.toLinearMap F.ker, fun i ↦ ⟨?_, ?_⟩, fun φ hφ μ hμ ↦ ?_⟩
    · have h4 := (key _ _).1 (h2 i).1
      push_cast
      exact h4
    · rw [add_sub_add_right_eq_sub]
      exact (h2 i).2
    · obtain ⟨φ, rfl⟩ := F.surjective φ
      obtain ⟨x, h4, h5⟩ := h3 φ (fun h ↦ hφ (by rw [h, map_zero])) (μ - K)
        ((key _ _).2 (by rwa [sub_add_cancel]))
      refine ⟨x + K, by push_cast; rw [← h4, sub_add_cancel], h5.imp (hspan ψ φ).2 fun h6 ↦ ?_⟩
      linarith
  · rintro ⟨E₀, E, ψ, h1, h2, h3⟩
    have hψ : (fun i : Fin 4 ↦ F (F.symm (ψ i))) = ψ := funext fun i ↦ F.apply_symm_apply _
    refine ⟨E₀ - K, fun i : Fin 4 ↦ E i - K, fun i : Fin 4 ↦ F.symm (ψ i),
      h1.map' F.symm.toLinearMap F.symm.ker, fun i ↦ ⟨?_, ?_⟩, fun φ hφ μ hμ ↦ ?_⟩
    · have h4 := (h2 i).1
      refine (key _ _).2 ?_
      rw [F.apply_symm_apply, h4]
      push_cast
      rw [sub_add_cancel]
    · rw [sub_sub_sub_cancel_right]
      exact (h2 i).2
    · obtain ⟨x, h4, h5⟩ := h3 (F φ) (fun h ↦ hφ (F.map_eq_zero_iff.1 h)) (μ + K) ((key _ _).1 hμ)
      refine ⟨x - K, by push_cast; rw [← h4, add_sub_cancel_right], h5.imp (fun h6 ↦ ?_)
        fun h6 ↦ by linarith⟩
      refine (hspan (fun i ↦ F.symm (ψ i)) φ).1 ?_
      rw [hψ]
      exact h6

/-- **The general theorem for the toric code in two fields**: one set of constants for all
`0 < κ ≤ κ'` and `0 ≤ h ≤ h₀`, for every `κ'` below the critical value. -/
theorem exists_hasFourLevels_of_abelian : ∃ lam : ℝ, 0 < lam ∧ ∀ b J κ' : ℝ, 0 < b → 0 < J →
    0 < κ' → κ' < lam * b → ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ κ ∈ Set.Ioc 0 κ', ∀ h ∈ Set.Icc 0 h₀,
        HasFourLevels L κ b J h C c g := by
  have : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  obtain ⟨lam, hlam, H⟩ := AbelianFields.exists_twoFieldOrder ℤˣ
  refine ⟨lam, hlam, fun b J κ' hb hJ hκ' hlt ↦ ?_⟩
  obtain ⟨h₀, C, c, g, hh₀, -, hc, hg, L₀, h1⟩ := (H (2 * b) (by positivity)).2 (2 * J) (2 * κ')
    (by positivity) (by positivity) (by linarith)
  exact ⟨h₀ / 2, C, c, g, by positivity, hc, hg, L₀, fun L _ hL κ hκ h hh ↦
    hasFourLevels_iff.2 ((h1 L hL).2 (2 * κ) ⟨by linarith [hκ.1], by linarith [hκ.2]⟩ (2 * h)
      ⟨by linarith [hh.1], by linarith [hh.2]⟩).hasLowLevels⟩

end LGT.Z2

end
