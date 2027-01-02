/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EnergyTransfer
import LGTLean.Net.GapNormBound
import LGTLean.Net.SpectrumDistance

/-!
# Operators that create one particle from the vacuum

Let the generator `H` of a unitary group have `0` as a simple lowest eigenvalue, with the unit
vector `Ω`, and a gap `m₀`. Let `M` be a closed preserved subspace, the states of one particle, with
the energies in `[m - δ, m + δ]`, and let all energies on its orthogonal complement have a distance
of at least `ρ` from `m`. Let `B = ∫ ψ(t) V(-t) A V(t) dt`, where the Fourier transform of `ψ` is
supported at a distance `≤ s` from `m`. If `s < ρ`, `s < m` and `s + δ < m₀`, then

* `B Ω ∈ M` (`ManyBody.UnitaryFlow.smear_vacuum_mem`);
* `B* Ω = 0` (`ManyBody.UnitaryFlow.adjoint_smear_vacuum`);
* `B₁* B₂ Ω` is a multiple of `Ω` for two such operators, **without an error**
  (`ManyBody.UnitaryFlow.adjoint_smear_mem_span`).

The last statement is a hypothesis of `ManyBody.tendsto_inner_two_particles` on the scalar products
of states of two particles. These are steps of the construction of Haag and Ruelle, see
arXiv:1412.2970 for lattice systems.
-/

open Filter MeasureTheory Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {V : UnitaryFlow E} {Ω : E} {m s : ℝ} {ψ : ℝ → ℂ}

omit [CompleteSpace E] in
theorem preserves_span_vacuum (hV : ∀ t, V t Ω = Ω) : V.Preserves (Submodule.span ℂ {Ω}) :=
  fun t x hx ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rwa [map_smul, hV]

/-- The vacuum as a band of the width zero. -/
theorem band_vacuum (hV : ∀ t, V t Ω = Ω) : ∀ x ∈ Submodule.span ℂ {Ω},
    ∃ y ∈ Submodule.span ℂ {Ω}, (x, y) ∈ V.generator.graph ∧
      ‖y - ((0 : ℝ) : ℂ) • x‖ ≤ 0 * ‖x‖ := fun x hx ↦
  ⟨0, Submodule.zero_mem _, mem_generator_graph_zero_iff.2 fun t ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, hV], by simp⟩

/-- The Fourier transform of the complex conjugate. -/
theorem integral_conj_eq_zero {c : ℝ}
    (hψs : ∀ ω : ℝ, s < |ω - c| → ∫ t : ℝ, ψ t * Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) = 0)
    (ω : ℝ) (hω : s < |ω - -c|) :
    ∫ t : ℝ, (starRingEnd ℂ) (ψ t) * Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) = 0 := by
  have h1 := hψs (-ω) (by rwa [show -ω - c = -(ω - -c) by ring, abs_neg])
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [← integral_conj, map_zero] at h2
  rw [← h2]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  beta_reduce
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

theorem integrable_conj_kernel (hψ : Integrable ψ) : Integrable fun t ↦ (starRingEnd ℂ) (ψ t) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hψ

variable (hψ : Integrable ψ) (hψc : Continuous ψ) (hs : 0 ≤ s) (hψs : ∀ ω : ℝ, s < |ω - m| →
  ∫ t : ℝ, ψ t * Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) = 0) (A : E →L[ℂ] E)
  (hV : ∀ t, V t Ω = Ω)
include hψc hs hψs hV

/-- **The averaged operator creates one particle from the vacuum.** -/
theorem smear_vacuum_mem {M : Submodule ℂ E} [M.HasOrthogonalProjection] (hM : V.Preserves M)
    {ρ : ℝ} (hρ : s < ρ) (hgap : ∀ u w, (u, w) ∈ V.generator.graph → u ∈ Mᗮ →
      ρ * ‖u‖ ≤ ‖w - (m : ℂ) • u‖) : V.smear hψ A Ω ∈ M := by
  refine V.smear_mem_of_gap hψ A (preserves_span_vacuum hV) hM le_rfl hs (band_vacuum hV) hψc hψs
    (by rwa [add_zero]) (fun u w huw hu ↦ ?_) (Submodule.mem_span_singleton_self Ω)
  rw [zero_add]
  exact hgap u w huw hu

variable {m₀ : ℝ} (hgap : IsGappedOperator V.generator 0 m₀)
include hgap

/-- **The adjoint annihilates the vacuum.** -/
theorem adjoint_smear_vacuum (hm : s < m) :
    ContinuousLinearMap.adjoint (V.smear hψ A) Ω = 0 := by
  rw [V.adjoint_smear hψ A (integrable_conj_kernel hψ)]
  have h1 : V.Preserves (⊥ : Submodule ℂ E) := fun t x hx ↦ by
    rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
    exact Submodule.zero_mem _
  refine (Submodule.mem_bot ℂ).1 (V.smear_mem_of_gap (integrable_conj_kernel hψ) _
    (preserves_span_vacuum hV) h1 (ρ := m) le_rfl hs (band_vacuum hV)
    (Complex.continuous_conj.comp hψc) (integral_conj_eq_zero hψs) (by rwa [add_zero])
    (fun u w huw _ ↦ ?_) (Submodule.mem_span_singleton_self Ω))
  rcases eq_or_ne u 0 with rfl | hu
  · rw [norm_zero, mul_zero]
    exact norm_nonneg _
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨e, he, hes⟩ := V.exists_mem_spectrumSet_abs_sub_le huw hu (lam := 0 + -m)
    (s := ‖w - ((0 + -m : ℝ) : ℂ) • u‖ / ‖u‖) (by rw [div_mul_cancel₀ _ hun.ne'])
  have he0 : 0 ≤ e := by
    by_cases h2 : (e : ℂ) = ((0 : ℝ) : ℂ)
    · exact (Complex.ofReal_injective h2).ge
    · obtain ⟨t, h3, h4⟩ := hgap.exists_le _ he h2
      rw [Complex.ofReal_injective h3]
      linarith [hgap.gap_pos]
  rw [← le_div_iff₀ hun]
  linarith [(abs_le.1 hes).2]

/-- **Two operators on the vacuum**: `B₁* B₂ Ω` is a multiple of `Ω`, if `B₂ Ω` is in the band. -/
theorem adjoint_smear_mem_span (hΩ : ‖Ω‖ = 1) {M : Submodule ℂ E} [CompleteSpace M]
    (hM : V.Preserves M) {δ : ℝ} (hδ : 0 ≤ δ) (hMδ : ∀ x ∈ M, ∃ y ∈ M,
      (x, y) ∈ V.generator.graph ∧ ‖y - (m : ℂ) • x‖ ≤ δ * ‖x‖) (hsδ : s + δ < m₀) {x : E}
    (hx : x ∈ M) : ∃ c : ℂ, ContinuousLinearMap.adjoint (V.smear hψ A) x = c • Ω := by
  rw [V.adjoint_smear hψ A (integrable_conj_kernel hψ)]
  have h1 := V.smear_mem_of_gap (integrable_conj_kernel hψ) (ContinuousLinearMap.adjoint A) hM
    (preserves_span_vacuum hV) hδ hs hMδ (Complex.continuous_conj.comp hψc)
    (integral_conj_eq_zero hψs) hsδ (fun u w huw hu ↦ by
      rw [add_neg_cancel, Complex.ofReal_zero, zero_smul, sub_zero]
      exact hgap.mul_norm_le hΩ (mem_generator_graph_zero_iff.2 hV) huw
        (Submodule.mem_orthogonal_singleton_iff_inner_right.1 hu)) hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  exact ⟨c, hc.symm⟩

end ManyBody.UnitaryFlow

end
