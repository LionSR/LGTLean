/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Ampliation
import LGTLean.Reduction.TwistedPartition

/-!
# Gibbs states of a system with a finite additional index

Let `ψ_k` be a complete orthonormal family of eigenvectors of `H = u + T` on `ℓ²(X)`, with the
eigenvalues `λ_k`, such that `z = ∑_k e^{-β λ_k}` converges (`IsThermalFamily`,
`LGTLean/Net/ThermalFamily.lean`). On `ℓ²(Y × X)`, with a finite set `Y`, the vectors `e_y ⊗ ψ_k`
are a complete orthonormal family of eigenvectors of `1 ⊗ H` with the partition function `|Y| z`.
For an operator `B` with `⟨e_y ⊗ f, B (e_y ⊗ f)⟩ = r_y ⟨f, Γ f⟩`,

    Tr (e^{-β (1 ⊗ H)} B) = (∑_y r_y) · Tr (e^{-β H} Γ).

## Main definitions

* `LGT.spectator`: the isometry `f ↦ e_y ⊗ f`.

## Main results

* `LGT.hasSum_inner_spectator`, `LGT.IsThermalFamily.spectator`,
  `LGT.IsThermalFamily.twistedPartition_spectator`.
-/

open ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {X Y η : Type*}

/-- The map `x ↦ (y, x)`. -/
def sectorEmb (y : Y) : X ↪ Y × X := ⟨fun x ↦ (y, x), fun _ _ h ↦ (Prod.ext_iff.1 h).2⟩

/-- **The vector `e_y ⊗ f`.** -/
def spectator (y : Y) : ℓ²(X, ℂ) →ₗᵢ[ℂ] ℓ²(Y × X, ℂ) := embedL2 (sectorEmb y)

theorem spectator_ketL2 (y : Y) (x : X) : spectator y (ketL2 x) = ketL2 (y, x) :=
  embedL2_ketL2 _ _

theorem spectator_apply (y : Y) (f : ℓ²(X, ℂ)) (x : X) : spectator y f (y, x) = f x :=
  embedL2_apply_map (sectorEmb y) f x

theorem spectator_apply_of_ne {y y' : Y} (h : y' ≠ y) (f : ℓ²(X, ℂ)) (x : X) :
    spectator y f (y', x) = 0 :=
  embedL2_apply_of_notMem (sectorEmb y) f fun _ h' ↦ h (Prod.ext_iff.1 h').1.symm

/-- The inner product with `e_y ⊗ f`. -/
theorem inner_spectator (y : Y) (f : ℓ²(X, ℂ)) (F : ℓ²(Y × X, ℂ)) :
    ⟪spectator y f, F⟫_ℂ = ⟪f, sliceL2 (Equiv.refl _) y F⟫_ℂ := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (spectator y f) F
  have h2 := lp.hasSum_inner (𝕜 := ℂ) f (sliceL2 (Equiv.refl (Y × X)) y F)
  refine h1.unique ?_
  refine ((sectorEmb y).injective.hasSum_iff (fun q hq ↦ ?_)).1 (h2.congr_fun fun x ↦ ?_)
  · obtain ⟨y', x⟩ := q
    have h : y' ≠ y := fun h ↦ hq ⟨x, by rw [h]; rfl⟩
    rw [spectator_apply_of_ne h, inner_zero_left]
  · change ⟪spectator y f (y, x), F (y, x)⟫_ℂ = ⟪f x, F (y, x)⟫_ℂ
    rw [spectator_apply]

/-- The slices of `e_y ⊗ f`. -/
theorem sliceL2_spectator_self (y : Y) (f : ℓ²(X, ℂ)) :
    sliceL2 (Equiv.refl _) y (spectator y f) = f :=
  lp.ext (funext fun x ↦ spectator_apply y f x)

theorem sliceL2_spectator_of_ne {y y' : Y} (h : y' ≠ y) (f : ℓ²(X, ℂ)) :
    sliceL2 (Equiv.refl _) y' (spectator y f) = 0 :=
  lp.ext (funext fun x ↦ spectator_apply_of_ne h f x)

/-- The operator `1 ⊗ O` maps `e_y ⊗ f` to `e_y ⊗ O f`. -/
theorem ampliation_spectator (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (y : Y) (f : ℓ²(X, ℂ)) :
    ampliation (Equiv.refl (Y × X)) O (spectator y f) = spectator y (O f) := by
  refine ext_sliceL2 (Equiv.refl _) fun y' ↦ ?_
  rw [sliceL2_ampliation]
  by_cases h : y' = y
  · subst h
    rw [sliceL2_spectator_self, sliceL2_spectator_self]
  · rw [sliceL2_spectator_of_ne h, sliceL2_spectator_of_ne h, map_zero]

variable [Fintype Y]

/-- **The vectors `e_y ⊗ ψ_k` are complete** if the `ψ_k` are. -/
theorem hasSum_inner_spectator {ψ : η → ℓ²(X, ℂ)}
    (hψ : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) (F : ℓ²(Y × X, ℂ)) :
    HasSum (fun q : Y × η ↦ ‖⟪spectator q.1 (ψ q.2), F⟫_ℂ‖ ^ 2) (‖F‖ ^ 2) := by
  have h1 := fun y ↦ hψ (sliceL2 (Equiv.refl (Y × X)) y F)
  have h2 : Summable fun q : Y × η ↦ ‖⟪ψ q.2, sliceL2 (Equiv.refl (Y × X)) q.1 F⟫_ℂ‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).2 ⟨fun y ↦ (h1 y).summable, .of_finite⟩
  simp only [inner_spectator]
  rw [← (h2.hasSum.prod_fiberwise h1).unique (hasSum_norm_sliceL2_sq (Equiv.refl (Y × X)) F)]
  exact h2.hasSum

variable {u : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {β : ℝ} {ψ : η → ℓ²(X, ℂ)} {lam p : η → ℝ}
  {z : ℝ}

/-- **The Gibbs state with an additional index**: the vectors `e_y ⊗ ψ_k`, the eigenvalues `λ_k`,
the weights `p_k / |Y|` and the partition function `|Y| z` are a thermal family of `1 ⊗ H`. -/
theorem IsThermalFamily.spectator [Nonempty Y] (h : IsThermalFamily u T β ψ lam p z) :
    IsThermalFamily (fun q : Y × X ↦ u q.2) (ampliation (Equiv.refl (Y × X)) T) β
      (fun q : Y × η ↦ LGT.spectator q.1 (ψ q.2)) (fun q ↦ lam q.2)
      (fun q ↦ p q.2 / Fintype.card Y) (Fintype.card Y * z) where
  orthonormal := by
    classical
    refine ⟨fun q ↦ by rw [LinearIsometry.norm_map, h.orthonormal.1], fun q q' hq ↦ ?_⟩
    change ⟪LGT.spectator q.1 (ψ q.2), LGT.spectator q'.1 (ψ q'.2)⟫_ℂ = 0
    rw [inner_spectator]
    by_cases hy : q.1 = q'.1
    · rw [hy, sliceL2_spectator_self]
      exact h.orthonormal.2 fun h0 ↦ hq (Prod.ext hy h0)
    · rw [sliceL2_spectator_of_ne hy, inner_zero_right]
  eigen q q' := by
    obtain ⟨y, k⟩ := q
    obtain ⟨y', x⟩ := q'
    simp only
    rw [ampliation_spectator]
    by_cases hy : y' = y
    · subst hy
      rw [spectator_apply, spectator_apply]
      exact h.eigen k x
    · rw [spectator_apply_of_ne hy, spectator_apply_of_ne hy]
      simp
  pos := mul_pos (by exact_mod_cast Fintype.card_pos) h.pos
  weight_eq q := by rw [h.weight_eq, div_div, mul_comm z]
  hasSum := by
    have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h1 := h.hasSum.div_const (Fintype.card Y : ℝ)
    have h2 : Summable fun q : Y × η ↦ p q.2 / Fintype.card Y :=
      (summable_prod_of_nonneg fun q ↦ div_nonneg (h.weight_pos _).le (Nat.cast_nonneg _)).2
        ⟨fun _ ↦ h1.summable, .of_finite⟩
    have h3 := h2.hasSum.prod_fiberwise fun _ ↦ h1
    have h4 := hasSum_fintype fun _ : Y ↦ 1 / (Fintype.card Y : ℝ)
    have h5 := h2.hasSum
    rw [h3.unique h4] at h5
    simpa [hY] using h5

/-- **The twisted partition function with a spectator**, for an operator with the diagonal elements
`⟨e_y ⊗ f, B (e_y ⊗ f)⟩ = r_y ⟨f, Γ f⟩`. -/
theorem IsThermalFamily.twistedPartition_spectator (h : IsThermalFamily u T β ψ lam p z)
    {B : ℓ²(Y × X, ℂ) →L[ℂ] ℓ²(Y × X, ℂ)} {Γ : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {r : Y → ℂ}
    (hB : ∀ y f, ⟪LGT.spectator y f, B (LGT.spectator y f)⟫_ℂ = r y * ⟪f, Γ f⟫_ℂ) :
    twistedPartition β (fun q : Y × η ↦ LGT.spectator q.1 (ψ q.2)) (fun q ↦ lam q.2) B =
      (∑ y, r y) * twistedPartition β ψ lam Γ := by
  have h1 := (h.summable_twistedPartition Γ)
  have h2 : ∀ y, HasSum (fun k ↦ (Real.exp (-(β * lam k)) : ℂ) *
      ⟪LGT.spectator y (ψ k), B (LGT.spectator y (ψ k))⟫_ℂ) (r y * twistedPartition β ψ lam Γ) :=
    fun y ↦ (h1.hasSum.mul_left (r y)).congr_fun fun k ↦ by rw [hB]; ring
  have h3 : Summable fun q : Y × η ↦ (Real.exp (-(β * lam q.2)) : ℂ) *
      ⟪LGT.spectator q.1 (ψ q.2), B (LGT.spectator q.1 (ψ q.2))⟫_ℂ := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun y ↦ (h2 y).summable.norm, .of_finite⟩)
  rw [Finset.sum_mul]
  exact (h3.hasSum.prod_fiberwise h2).unique (hasSum_fintype _)

end LGT
