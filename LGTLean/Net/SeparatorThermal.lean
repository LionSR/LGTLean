/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SectorSeparator
import LGTLean.Net.SymmetricThermal

/-!
# The mutual information of a symmetric Gibbs state and a separating part

Let `ρ` be the Gibbs state of `H = u_X + u_Y + S_X ⊗ 1 + 1 ⊗ S_Y + C` on the subspace of
`ℓ²(Y × X)` given by a symmetry `𝒢` of `ℓ²(X ⊕ Y)` and a symmetry `𝓡` of `X` alone, as in
`LGTLean/Net/SymmetricThermal.lean`. Let `X = X₀ × F`, and let `𝒢` act on `ℓ²(X)` through `ℓ²(F)`
alone. Then

`S(ρ_X) + S(ρ_Y) ≤ S(ρ) + 2 β ‖C‖ + 2 S(ρ_F)`

(`LGT.IsThermalFamily.marginalEntropy_add_le_of_separator`). For a lattice gauge theory `F` is the
set of the links from the first region to the second, so all terms on the right side but the first
are of the size of the boundary. The entropy `S(ρ_F)` may be infinite in this statement.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

variable {X Y Z X₀ F η : Type*} (e : Z ≃ Y × X) (eF : X ≃ X₀ × F) {ψ : η → ℓ²(Z, ℂ)} {p : η → ℝ}

/-- The configurations of `F` in `X ⊕ Y`, with a configuration of `X₀`. -/
def separatorEmb (x : X₀) : F ↪ X ⊕ Y :=
  ⟨fun f ↦ .inl (eF.symm (x, f)), fun f f' h ↦ by simpa using h⟩

/-- The configurations of the two parts, with `F` split off. -/
def separatorSplit : Z ≃ (Y × X₀) × F :=
  e.trans (((Equiv.refl Y).prodCongr eF).trans (Equiv.prodAssoc Y X₀ F).symm)

theorem separatorFamily_inr (x : X₀) (y : Y) (κ : η) :
    separatorFamily (fun x ↦ embedL2 (separatorEmb (Y := Y) eF x))
        (rangeFamily (fun κ ↦ kernelOp e (ψ κ)) p) (x, (.inr y, κ)) =
      marginalFamily (separatorSplit e eF) ψ p ((y, x), κ) := by
  ext f
  rw [separatorFamily]
  change ContinuousLinearMap.adjoint (embedL2 (separatorEmb (Y := Y) eF x)).toContinuousLinearMap
    (rangeFamily (fun κ ↦ kernelOp e (ψ κ)) p (.inr y, κ)) f = _
  rw [rangeFamily_kernelOp_inr, ← inner_ketL2, separator_adjoint_inner
    (I := fun x ↦ embedL2 (separatorEmb (Y := Y) eF x)) x, embedL2_ketL2, inner_ketL2]
  exact inlL2_apply_inl _ _

theorem separatorFamily_inl (x : X₀) (x' : X) (κ : η) :
    separatorFamily (fun x ↦ embedL2 (separatorEmb (Y := Y) eF x))
        (rangeFamily (fun κ ↦ kernelOp e (ψ κ)) p) (x, (.inl x', κ)) = 0 := by
  rw [separatorFamily]
  change ContinuousLinearMap.adjoint (embedL2 (separatorEmb (Y := Y) eF x)).toContinuousLinearMap
    (rangeFamily (fun κ ↦ kernelOp e (ψ κ)) p (.inl x', κ)) = _
  rw [rangeFamily_kernelOp_inl, map_zero]

variable {uX : X → ℝ} {uY : Y → ℝ}
  {SX : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {SY : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)} {C : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
  {β : ℝ} {lam : η → ℝ} {z : ℝ} {K : Type*} {d : K → ℕ} {M : K → Type*}
  {𝒢 : Set (ℓ²(X ⊕ Y, ℂ) →L[ℂ] ℓ²(X ⊕ Y, ℂ))} {𝓡 : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))}
  {J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] ℓ²(X ⊕ Y, ℂ)}

/-- **The boundary terms are at most twice the entropy of the separating part.** -/
theorem tsum_symmetryWeight_le (hp : ∀ κ, 0 ≤ p κ) (hψ : ∀ κ, ‖ψ κ‖ = 1) (hp1 : HasSum p 1)
    (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) (hJ : IsSymmetrySectors 𝒢 J)
    (hC : ∀ κ, ∀ g ∈ 𝒢, Commute g (kernelOp e (ψ κ)))
    (hact : ∀ g ∈ 𝒢, ∃ h : ℓ²(F, ℂ) →L[ℂ] ℓ²(F, ℂ), ∀ x f,
      g (embedL2 (separatorEmb eF x) f) = embedL2 (separatorEmb eF x) (h f)) :
    ∑' k, (ENNReal.ofReal (Real.negMulLog (symmetryWeight e ψ p J k)) +
      2 * ENNReal.ofReal (symmetryWeight e ψ p J k * Real.log (d k))) ≤
        2 * marginalEntropy (separatorSplit e eF) ψ p := by
  set Ψ := rangeFamily (fun κ ↦ kernelOp e (ψ κ)) p with hΨdef
  set I := fun x ↦ embedL2 (separatorEmb (Y := Y) eF x) with hI
  have hΨ : HasSum (fun q ↦ ‖Ψ q‖ ^ 2) 1 := hasSum_rangeFamily_kernelOp e hp hψ hp1
  have hM := hasSum_norm_sq_marginalFamily (separatorSplit e eF) hp hψ hp1
  let j : (Y × X₀) × η → X₀ × ((X ⊕ Y) × η) := fun q ↦ (q.1.2, (.inr q.1.1, q.2))
  have hj : Function.Injective j := fun q q' h ↦ by
    simp only [j, Prod.mk.injEq, Sum.inr.injEq] at h
    exact Prod.ext (Prod.ext h.2.1 h.1) h.2.2
  have hj1 : ∀ q, separatorFamily I Ψ (j q) = marginalFamily (separatorSplit e eF) ψ p q :=
    fun q ↦ separatorFamily_inr e eF q.1.2 q.1.1 q.2
  have hj0 : ∀ q ∉ Set.range j, separatorFamily I Ψ q = 0 := by
    rintro ⟨x, x' | y, κ⟩ h
    · exact separatorFamily_inl e eF x x' κ
    · exact (h ⟨((y, x), κ), rfl⟩).elim
  have hF : HasSum (fun q ↦ ‖separatorFamily I Ψ q‖ ^ 2) 1 := by
    refine (hj.hasSum_iff fun q hq ↦ ?_).1 (hM.congr_fun fun q ↦ ?_)
    · rw [hj0 q hq, norm_zero, zero_pow two_ne_zero]
    · rw [Function.comp_apply, hj1]
  obtain ⟨ι, u, r, hu, hle⟩ := tsum_sector_le_of_separator hJ h𝒢 (I := I) (fun x x' h f f' ↦ by
      refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique (hasSum_zero.congr_fun fun w ↦ ?_)
      by_cases hw : ∃ f, separatorEmb (Y := Y) eF x f = w
      · obtain ⟨f₀, rfl⟩ := hw
        rw [embedL2_apply_of_notMem (separatorEmb eF x') f' fun f₁ h1 ↦ h (by
          have h2 : (eF.symm (x', f₁)) = eF.symm (x, f₀) := Sum.inl_injective h1
          exact (congrArg Prod.fst (eF.symm.injective h2)).symm), inner_zero_right]
      · rw [embedL2_apply_of_notMem (separatorEmb eF x) f fun f₁ h1 ↦ hw ⟨f₁, h1⟩,
          inner_zero_left]) hact hΨ hF
    fun g hg ↦ commute_densityOperator_rangeFamily hΨ.summable (fun κ ↦ hC κ g hg)
      fun κ ↦ commute_star_of_commute h𝒢 (hC κ) g hg
  have hu' := (hu.of_isometry (LinearIsometry.id (R := ℂ)) (χ' := marginalFamily
    (separatorSplit e eF) ψ p) hj hj1 hj0 hF.summable).2
  rw [marginalEntropy, hu'.entanglementEntropy_eq hM]
  refine le_trans ?_ (mul_le_mul_right hle 2)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  rw [mul_add, two_mul (ENNReal.ofReal (Real.negMulLog _))]
  exact add_le_add (self_le_add_left _ _) le_rfl

/-- **The mutual information of a symmetric Gibbs state** is at most `2 β ‖C‖ + 2 S(ρ_F)`, if the
symmetry of both parts acts on the first one through `F` alone. -/
theorem IsThermalFamily.marginalEntropy_add_le_of_separator
    (h : IsThermalFamily (fun z ↦ uX (e z).2 + uY (e z).1)
      (ampliation e SX + ampliation (e.trans (Equiv.prodComm Y X)) SY + C) β ψ lam p z)
    (hX : ∀ x, 0 ≤ uX x) (hY : ∀ y, 0 ≤ uY y)
    (hT : IsSelfAdjoint (ampliation e SX + ampliation (e.trans (Equiv.prodComm Y X)) SY + C))
    (hβ : 0 < β) (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) (hJ : IsSymmetrySectors 𝒢 J)
    (hC : ∀ κ, ∀ g ∈ 𝒢, Commute g (kernelOp e (ψ κ)))
    (hR : ∀ κ, ∀ U ∈ 𝓡, ampliation e U (ψ κ) = ψ κ)
    (hspan : ∀ Φ, (∀ g ∈ 𝒢, Commute g (kernelOp e Φ)) → (∀ U ∈ 𝓡, ampliation e U Φ = Φ) →
      HasSum (fun κ ↦ ‖⟪ψ κ, Φ⟫_ℂ‖ ^ 2) (‖Φ‖ ^ 2))
    (hact : ∀ g ∈ 𝒢, ∃ h : ℓ²(F, ℂ) →L[ℂ] ℓ²(F, ℂ), ∀ x f,
      g (embedL2 (separatorEmb eF x) f) = embedL2 (separatorEmb eF x) (h f)) :
    marginalEntropy e ψ p + marginalEntropy (e.trans (Equiv.prodComm Y X)) ψ p ≤
      ∑' κ, ENNReal.ofReal (Real.negMulLog (p κ)) + ENNReal.ofReal (2 * β * ‖C‖) +
        2 * marginalEntropy (separatorSplit e eF) ψ p :=
  (h.marginalEntropy_add_le_of_symmetry e hX hY hT hβ h𝒢 hJ hC hR hspan).trans
    (add_le_add le_rfl (tsum_symmetryWeight_le e eF (fun k ↦ (h.weight_pos k).le)
      h.orthonormal.1 h.hasSum h𝒢 hJ hC hact))

end LGT

end
