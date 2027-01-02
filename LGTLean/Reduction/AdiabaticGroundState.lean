/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adiabatic.DiagonalOperator
import LGTLean.Reduction.GroundStateSector

/-!
# The adiabatic theorem for a ground state with a gap

Let `H(t) = a(t) (d + S(t))`, `0 ≤ t ≤ τ`, on `ℓ²(X)`, with a real function `d` of the
configurations, bounded or not, bounded self-adjoint operators `S(t)`, twice differentiable in norm,
and a differentiable factor `a(t) > 0`. Let `Ω(t)` be a normalized ground state of `d + S(t)` with a
gap `Δ(t) > 0` above it (`LGT.FluxTail.IsGappedGroundState`), continuous in `t`. Nothing is assumed
about the dependence of `Ω(t)` on `t`; its phase is arbitrary. For the solution `ψ` of `i ψ' = H ψ`
(`ManyBody.IsDrivenSolution`) the part of `ψ(t)` orthogonal to `Ω(t)` satisfies

  `‖ψ(t) - ⟨Ω(t), ψ(t)⟩ Ω(t)‖ ≤ ‖ψ(0) - ⟨Ω(0), ψ(0)⟩ Ω(0)‖ + (b(0) + b(t) + ∫₀ᵗ κ) ‖ψ(0)‖`,
  `b = ‖S'‖ / (a Δ²)`, `κ ≥ (‖S''‖ / Δ² + 7 ‖S'‖² / Δ³) / a + |a'| ‖S'‖ / (a² Δ²)`

(`LGT.FluxTail.norm_sub_groundState_le`). If the right side is at most `ε` and `ψ(0)` is normalized,
the fidelity is `|⟨Ω(t), ψ(t)⟩|² ≥ 1 - ε²` (`LGT.FluxTail.one_sub_sq_le_norm_inner_sq`).
The solution exists for every initial vector
(`LGT.FluxTail.exists_isDrivenSolution_scaled`).

*Proof.* The gap, tested on finitely supported functions, holds on the domain of `d`
(`LGT.FluxTail.IsGappedGroundState.mul_norm_sub_sq_le`), so the projection on `Ω(t)` separates the
spectrum of `d + S(t)` (`LGT.FluxTail.IsGappedGroundState.isSpectralSeparation`). The ground state
energy is Lipschitz in `S` (`LGT.FluxTail.IsGappedGroundState.abs_energy_sub_le`). Then
`ManyBody.IsGappedPath.norm_sub_projection_le` applies.

If `ψ(0)` is the ground state of `d + T'` instead of `d + S(0)`, the first term is at most
`2 ‖T' - S(0)‖ / Δ(0)` (`LGT.FluxTail.IsGappedGroundState.mul_norm_sub_le`).

The bound is one for the vector. For a lattice Hamiltonian `‖S'‖` is a sum over the terms, so the
bound grows with the volume at a fixed rate of change.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`. They are not
taken from a source; see `LGTLean/Net/Adiabatic/Evolution.lean` for the literature on the theorem
for bounded operators.
-/

open ManyBody Filter Topology Set
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {d : X → ℝ} {T T' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω Ω' : ℓ²(X, ℂ)}
  {E₀ E₀' Δ Δ' : ℝ}

/-! ### The gap on the domain of the Hamiltonian -/

/-- The graph of `d + T`. -/
theorem mem_graph_vadd_diagonalOperator {u w : ℓ²(X, ℂ)} :
    (u, w) ∈ ((T : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) +ᵥ diagonalOperator d).graph ↔
      ∀ x, d x * u x + T u x = w x := by
  rw [LinearPMap.mem_graph_vadd_iff, mem_graph_diagonalOperator]
  refine forall_congr' fun x ↦ ?_
  change w x - T u x = _ ↔ _
  rw [sub_eq_iff_eq_add, eq_comm]

/-- The eigenvalue equation in the graph of `d + T`. -/
theorem IsGappedGroundState.mem_graph (h : IsGappedGroundState d T Ω E₀ Δ) :
    (Ω, (E₀ : ℂ) • Ω) ∈ ((T : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) +ᵥ diagonalOperator d).graph :=
  mem_graph_vadd_diagonalOperator.2 h.eigen

/-- For `H u = w` the component of `w` along the ground state is `E₀` times that of `u`. -/
theorem IsGappedGroundState.inner_eq (h : IsGappedGroundState d T Ω E₀ Δ) (hT : IsSelfAdjoint T)
    {u w : ℓ²(X, ℂ)}
    (hu : (u, w) ∈ ((T : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) +ᵥ diagonalOperator d).graph) :
    ⟪Ω, w⟫_ℂ = E₀ * ⟪Ω, u⟫_ℂ := by
  have h1 := ((isSelfAdjoint_diagonalOperator d).vadd hT).mem_graph_iff_inner.mp hu _ _ h.mem_graph
  rw [inner_smul_left, Complex.conj_ofReal] at h1
  exact h1.symm

/-- **The gap on the domain of `d`**: `Δ ‖u - ⟨Ω, u⟩ Ω‖² ≤ Re ⟨u, (H - E₀) u⟩`. -/
theorem IsGappedGroundState.mul_norm_sub_sq_le (h : IsGappedGroundState d T Ω E₀ Δ)
    (hT : IsSelfAdjoint T) {u w : ℓ²(X, ℂ)}
    (hu : (u, w) ∈ ((T : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) +ᵥ diagonalOperator d).graph) :
    Δ * ‖u - ⟪Ω, u⟫_ℂ • Ω‖ ^ 2 ≤ (⟪u, w - (E₀ : ℂ) • u⟫_ℂ).re := by
  have h1 := h.mul_norm_sq_le (u := u) (r := w - (E₀ : ℂ) • u) fun x ↦ by
    rw [mem_graph_vadd_diagonalOperator.1 hu x]
    exact (add_sub_cancel _ _).symm
  have h2 : ⟪Ω, w - (E₀ : ℂ) • u⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, h.inner_eq hT hu, sub_self]
  rwa [inner_sub_left, inner_smul_left, h2, mul_zero, sub_zero] at h1

/-- **The projection on the ground state separates the spectrum of `d + T`**, with the gap `Δ`. -/
theorem IsGappedGroundState.isSpectralSeparation (h : IsGappedGroundState d T Ω E₀ Δ)
    (hT : IsSelfAdjoint T) :
    IsSpectralSeparation ((T : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) +ᵥ diagonalOperator d)
      (InnerProductSpace.rankOne ℂ Ω Ω) E₀ 0 Δ := by
  have hp : ∀ x, InnerProductSpace.rankOne ℂ Ω Ω x = ⟪Ω, x⟫_ℂ • Ω := fun _ ↦ rfl
  refine ⟨fun {x y} hxy ↦ ?_, fun {x y} hxy hx ↦ ?_, fun {x y} hxy hx ↦ ?_⟩
  · have h1 := Submodule.smul_mem _ ⟪Ω, x⟫_ℂ h.mem_graph
    rw [hp, hp, h.inner_eq hT hxy, mul_comm, mul_smul]
    exact h1
  · have h1 := Submodule.smul_mem _ ⟪Ω, x⟫_ℂ h.mem_graph
    rw [Prod.smul_mk, smul_comm, ← hp, hx] at h1
    rw [LinearPMap.mem_graph_snd_inj _ hxy h1 rfl, sub_self, norm_zero, zero_mul]
  · have h0 : ⟪Ω, x⟫_ℂ • Ω = 0 := hx
    have h1 := h.mul_norm_sub_sq_le hT hxy
    rw [h0, sub_zero] at h1
    have h2 := h1.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    rw [zero_add]
    by_cases hx0 : ‖x‖ = 0
    · rw [hx0, mul_zero]
      exact norm_nonneg _
    · refine le_of_mul_le_mul_left ?_ ((norm_nonneg x).lt_of_ne' hx0)
      linarith

/-- **The ground state energy is monotone** up to the norm of the difference: `E₀ ≤ E₀' + ‖T - T'‖`
for the ground states of `d + T` and `d + T'`. -/
theorem IsGappedGroundState.energy_le (h : IsGappedGroundState d T Ω E₀ Δ) (hT : IsSelfAdjoint T)
    (hΔ : 0 ≤ Δ) (h' : IsGappedGroundState d T' Ω' E₀' Δ') : E₀ ≤ E₀' + ‖T - T'‖ := by
  have h1 : (Ω', (E₀' : ℂ) • Ω' + (T - T') Ω') ∈
      ((T : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) +ᵥ diagonalOperator d).graph :=
    mem_graph_vadd_diagonalOperator.2 fun x ↦ by
      change _ = (E₀' : ℂ) * Ω' x + (T Ω' x - T' Ω' x)
      linear_combination h'.eigen x
  have h2 := (mul_nonneg hΔ (sq_nonneg _)).trans (h.mul_norm_sub_sq_le hT h1)
  have h3 : ⟪Ω', (E₀' : ℂ) • Ω' + (T - T') Ω' - (E₀ : ℂ) • Ω'⟫_ℂ =
      ((E₀' - E₀ : ℝ) : ℂ) + ⟪Ω', (T - T') Ω'⟫_ℂ := by
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, h'.norm_eq_one]
    push_cast
    ring
  rw [h3, Complex.add_re, Complex.ofReal_re] at h2
  have h4 : (⟪Ω', (T - T') Ω'⟫_ℂ).re ≤ ‖T - T'‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [h'.norm_eq_one, one_mul]
    exact (T - T').unit_le_opNorm _ h'.norm_eq_one.le
  linarith

/-- **The ground state energy is a Lipschitz function** of the bounded part. -/
theorem IsGappedGroundState.abs_energy_sub_le (h : IsGappedGroundState d T Ω E₀ Δ)
    (hT : IsSelfAdjoint T) (hΔ : 0 ≤ Δ) (h' : IsGappedGroundState d T' Ω' E₀' Δ')
    (hT' : IsSelfAdjoint T') (hΔ' : 0 ≤ Δ') : |E₀ - E₀'| ≤ ‖T - T'‖ := by
  have h1 := h.energy_le hT hΔ h'
  have h2 := h'.energy_le hT' hΔ' h
  rw [norm_sub_rev] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **The ground states of two Hamiltonians** `d + T` and `d + T'`: the part of the second
orthogonal to the first has norm at most `2 ‖T - T'‖ / Δ`, with the gap `Δ` of the first. -/
theorem IsGappedGroundState.mul_norm_sub_le (h : IsGappedGroundState d T Ω E₀ Δ)
    (hT : IsSelfAdjoint T) (hΔ : 0 ≤ Δ) (h' : IsGappedGroundState d T' Ω' E₀' Δ')
    (hT' : IsSelfAdjoint T') (hΔ' : 0 ≤ Δ') :
    Δ * ‖Ω' - ⟪Ω, Ω'⟫_ℂ • Ω‖ ≤ 2 * ‖T - T'‖ := by
  have h1 := h.mul_norm_sq_le (u := Ω') (r := (T - T') Ω' + ((E₀' - E₀ : ℝ) : ℂ) • Ω') fun x ↦ by
    change _ = (E₀ : ℂ) * Ω' x + (T Ω' x - T' Ω' x + ((E₀' - E₀ : ℝ) : ℂ) * Ω' x)
    push_cast
    linear_combination h'.eigen x
  have h2 : ‖(T - T') Ω' + ((E₀' - E₀ : ℝ) : ℂ) • Ω'‖ ≤ 2 * ‖T - T'‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, h'.norm_eq_one, mul_one,
      two_mul]
    exact add_le_add ((T - T').unit_le_opNorm _ h'.norm_eq_one.le)
      (h.abs_energy_sub_le hT hΔ h' hT' hΔ')
  set z := Ω' - ⟪Ω, Ω'⟫_ℂ • Ω
  by_cases hz : ‖z‖ = 0
  · rw [hz, mul_zero]
    positivity
  · refine le_of_mul_le_mul_left ?_ ((norm_nonneg z).lt_of_ne' hz)
    have h3 := h1.trans ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg z))))
    linarith

/-! ### The adiabatic theorem -/

/-- **The fidelity** of a normalized vector whose part orthogonal to `Ω` has norm at most `ε`. -/
theorem one_sub_sq_le_norm_inner_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {Ω ψ : F} (hΩ : ‖Ω‖ = 1) (hψ : ‖ψ‖ = 1) {ε : ℝ} (h : ‖ψ - ⟪Ω, ψ⟫_ℂ • Ω‖ ≤ ε) :
    1 - ε ^ 2 ≤ ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 := by
  have h1 : ‖ψ‖ ^ 2 = ‖⟪Ω, ψ⟫_ℂ • Ω‖ ^ 2 + ‖ψ - ⟪Ω, ψ⟫_ℂ • Ω‖ ^ 2 := by
    have h2 : ⟪⟪Ω, ψ⟫_ℂ • Ω, ψ - ⟪Ω, ψ⟫_ℂ • Ω⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
      simp
    have h3 := norm_add_sq (𝕜 := ℂ) (⟪Ω, ψ⟫_ℂ • Ω) (ψ - ⟪Ω, ψ⟫_ℂ • Ω)
    rw [add_sub_cancel, h2] at h3
    simpa using h3
  rw [hψ, norm_smul, hΩ, mul_one] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith

variable {S S' S'' : ℝ → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {a a' : ℝ → ℝ} {Ω : ℝ → ℓ²(X, ℂ)}
  {E₀ Δ : ℝ → ℝ} {τ : ℝ}

/-- **The solution exists** for every initial vector. It is unique by
`ManyBody.IsDrivenSolution.unique`. -/
theorem exists_isDrivenSolution_scaled (d : X → ℝ) (hSs : ∀ t, IsSelfAdjoint (S t))
    (hSc : Continuous S) {M : ℝ} (hSM : ∀ t, ‖S t‖ ≤ M) (hac : Continuous a) {A : ℝ}
    (haA : ∀ t, |a t| ≤ A) (x : ℓ²(X, ℂ)) :
    ∃ ψ, IsDrivenSolution (fun s k ↦ a s * d k) (fun s ↦ (a s : ℂ) • S s) x ψ := by
  have hc : Continuous fun s ↦ (a s : ℂ) • S s := (Complex.continuous_ofReal.comp hac).smul hSc
  have hW : ∀ s k, |a s * d k| ≤ A * |d k| := fun s k ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (haA s) (abs_nonneg _)
  have hβ : ∀ s, ‖(a s : ℂ) • S s‖ ≤ A * M := fun s ↦ by
    rw [norm_smul, Complex.norm_real]
    exact mul_le_mul (haA s) (hSM s) (norm_nonneg _) ((abs_nonneg _).trans (haA 0))
  have hs : ∀ s, IsSelfAdjoint ((a s : ℂ) • S s) := fun s ↦ by
    rw [isSelfAdjoint_iff, star_smul, (hSs s).star_eq, Complex.star_def, Complex.conj_ofReal]
  exact exists_isDrivenSolution (fun k ↦ (hac.mul continuous_const).aestronglyMeasurable) hW
    (fun z ↦ hc.clm_apply continuous_const) hβ hs x

/-- **The adiabatic theorem for the ground state** of `a(t) (d + S(t))` with an unbounded function
`d`. See the header of the file. The bounds `M` and `A` of `S` and `a` do not enter the estimate;
they and the values outside `[0, τ]` occur only since the equation of
`ManyBody.IsDrivenSolution` is one for all times. -/
theorem norm_sub_groundState_le
    (h : ∀ t ∈ Icc 0 τ, IsGappedGroundState d (S t) (Ω t) (E₀ t) (Δ t))
    (hΔ : ∀ t ∈ Icc 0 τ, 0 < Δ t) (hΔc : ContinuousOn Δ (Icc 0 τ))
    (hSs : ∀ t, IsSelfAdjoint (S t)) (hSc : Continuous S) {M : ℝ} (hSM : ∀ t, ‖S t‖ ≤ M)
    (hac : Continuous a) {A : ℝ} (haA : ∀ t, |a t| ≤ A)
    (hS : ∀ t ∈ Icc 0 τ, HasDerivWithinAt S (S' t) (Icc 0 τ) t)
    (hS' : ∀ t ∈ Icc 0 τ, HasDerivWithinAt S' (S'' t) (Icc 0 τ) t)
    (ha : ∀ t ∈ Icc 0 τ, HasDerivWithinAt a (a' t) (Icc 0 τ) t) (ha0 : ∀ t ∈ Icc 0 τ, 0 < a t)
    {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκb : ∀ t ∈ Icc 0 τ, (‖S'' t‖ / Δ t ^ 2 + 7 * ‖S' t‖ ^ 2 / Δ t ^ 3) / a t +
      |a' t| * ‖S' t‖ / (a t ^ 2 * Δ t ^ 2) ≤ κ t)
    {x : ℓ²(X, ℂ)} {ψ : ℝ → ℓ²(X, ℂ)}
    (hψ : IsDrivenSolution (fun s k ↦ a s * d k) (fun s ↦ (a s : ℂ) • S s) x ψ) {t : ℝ}
    (ht : t ∈ Icc 0 τ) :
    ‖ψ t - ⟪Ω t, ψ t⟫_ℂ • Ω t‖ ≤ ‖x - ⟪Ω 0, x⟫_ℂ • Ω 0‖ + (‖S' 0‖ / (a 0 * Δ 0 ^ 2) +
      ‖S' t‖ / (a t * Δ t ^ 2) + ∫ s in (0 : ℝ)..t, κ s) * ‖x‖ := by
  have hE : ContinuousOn E₀ (Icc 0 τ) := fun s hs ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (g := fun u ↦ ‖S u - S s‖) ?_
      (((tendsto_iff_norm_sub_tendsto_zero.1 (hSc.tendsto s))).mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (h u hu).abs_energy_sub_le (hSs u) (hΔ u hu).le (h s hs) (hSs s) (hΔ s hs).le
  have hP : ∀ s ∈ Icc 0 τ, IsStarProjection (InnerProductSpace.rankOne ℂ (Ω s) (Ω s)) :=
    fun s hs ↦ InnerProductSpace.isStarProjection_rankOne_self (h s hs).norm_eq_one
  obtain ⟨L, hL⟩ := exists_isGappedPath (isSelfAdjoint_diagonalOperator d) (fun s _ ↦ hSs s) hP
    (fun s hs ↦ (h s hs).isSpectralSeparation (hSs s)) (fun _ _ ↦ le_rfl) hΔ hSc.continuousOn hE
    continuousOn_const hΔc
  rw [← generator_diagonalFlow] at hL
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (haA 0)
  have hsol := hψ.isInteractionSolution hac haA ((Complex.continuous_ofReal.comp hac).smul hSc)
    (β := A * M) (fun s ↦ by
      rw [norm_smul, Complex.norm_real]
      exact mul_le_mul (haA s) (hSM s) (norm_nonneg _) hA0) (Icc 0 τ)
  have key := hL.norm_sub_projection_le (fun s _ ↦ hSs s) hS hS'
    (fun s _ ↦ ((hac.integral_hasStrictDerivAt 0 s).hasDerivAt).hasDerivWithinAt) ha ha0 hκ hκb
    hsol ht
  rw [hψ.zero] at key
  exact key

end FluxTail

end LGT

end
