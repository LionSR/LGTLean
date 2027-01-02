/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.InfiniteVolume

/-!
# Symmetries that move the terms of the interaction

Let `C` be a bounded operator with `C h_k = h_{σ k} C` for a permutation `σ` of the terms, for
example a translation of an infinite lattice. The diagonal part `d` of the formal Hamiltonian
`d + Σ_k h_k` is defined relative to a reference configuration in every class of configurations that
differ on finitely many sites, so `C` carries it to `d + g`, where `g` commutes with the local
operators.

`LGT.semiconjBy_limitDynamics_of_perm`: **such a symmetry commutes with the dynamics in infinite
volume**: if `C A = A' C`, then `C τ_t(A) = τ_t(A') C`.
-/

open Filter Finset ManyBody Topology
open scoped lp

noncomputable section

namespace LGT

open FluxTail UniformTrotter LocalNet

variable {X V K : Type*} {d g : X → ℝ}

section Propagator

open Propagator

variable {W W' C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hW : IsSelfAdjoint W) (hW' : IsSelfAdjoint W')
  (hd : ∀ t ψ, C (phase d t ψ) = phase d t (phase g t (C ψ)))
  (hg : ∀ t ψ, phase g t (W' ψ) = W' (phase g t ψ)) (hC : ∀ ψ, C (W ψ) = W' (C ψ))

/-- The phases of two functions commute. -/
theorem phase_comm (f g : X → ℝ) (s t : ℝ) (ψ : ℓ²(X, ℂ)) :
    phase f s (phase g t ψ) = phase g t (phase f s ψ) :=
  lp.ext <| funext fun x ↦ by
    simp only [phase_apply]
    ring

include hd hg hC in
/-- **A symmetry up to a function that commutes with the interaction.** -/
theorem map_propagator_of_shift (t : ℝ) (ψ : ℓ²(X, ℂ)) :
    C (propagator d hW t ψ) = phase g t (propagator d hW' t (C ψ)) := by
  have h : ∀ t, HasDerivAt (fun t ↦ C (solution d W ψ t))
      (field d W' t (C (solution d W ψ t))) t := fun t ↦
    ((C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_solution d W ψ t)).congr_deriv (by
        change C (field d W t _) = _
        rw [field_apply, field_apply, map_smul, hd, hC, hd, hg, phase_comm g d,
          phase_phase, neg_add_cancel, phase_zero])
  have h1 := congrFun (eq_solution h) t
  simp only [solution_zero] at h1
  rw [propagator_apply, propagator_apply, hd, h1, phase_comm]

include hd hg hC in
/-- The same for the evolution of the operators, if `g` commutes with the operator. -/
theorem semiconjBy_heisenberg_of_shift {A A' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hA : SemiconjBy C A A') (hgA : ∀ t ψ, phase g t (A' ψ) = A' (phase g t ψ)) (t : ℝ) :
    SemiconjBy C (heisenberg d hW t A) (heisenberg d hW' t A') := by
  have h1 := map_propagator_of_shift hW hW' hd hg hC
  have h2 : ∀ s t ψ, propagator d hW' s (phase g t ψ) = phase g t (propagator d hW' s ψ) :=
    fun s t ψ ↦ (map_propagator hW' (S := phase g t) (fun _ _ ↦ phase_comm _ _ _ _ _) (hg t)
      s ψ).symm
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  change C (heisenberg d hW t A ψ) = heisenberg d hW' t A' (C ψ)
  rw [heisenberg_apply_apply, heisenberg_apply_apply, h1]
  have h3 : C (A (propagator d hW t ψ)) = A' (C (propagator d hW t ψ)) :=
    congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (propagator d hW t ψ)) hA.eq
  rw [h3, h1, ← hgA, h2, phase_phase, neg_add_cancel, phase_zero]

end Propagator

variable {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V} {Φ : 𝔄.Interaction S}
  {n q : ℕ} {J : ℝ} (h𝔄 : 𝔄.IsCommutantNet) (hΦ : Φ.IsUniform n q J) (hd : IsOnSite 𝔄 d)

/-- **The symmetries that move the terms are symmetries of the dynamics in infinite volume.** Let
`C h_k = h_{σ k} C` for all terms, and `C e^{-i t d} = e^{-i t (d + g)} C` for a function `g` that
commutes with the local operators. Then `C A = A' C` implies `C τ_t(A) = τ_t(A') C`. -/
theorem semiconjBy_limitDynamics_of_perm {C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (σ : Equiv.Perm K)
    (hCd : ∀ t ψ, C (phase d t ψ) = phase d t (phase g t (C ψ)))
    (hg : ∀ Y, ∀ A ∈ 𝔄.region Y, ∀ t, Commute (phase g t) A)
    (hC : ∀ k, C * Φ.term k = Φ.term (σ k) * C) {A A' : starQuasiLocal h𝔄}
    (h : SemiconjBy C (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (A' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) (t : ℝ) :
    SemiconjBy C (limitDynamics h𝔄 hΦ hd t A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
      (limitDynamics h𝔄 hΦ hd t A' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := by
  have hmap : Tendsto (fun F : Finset K ↦ F.map σ.toEmbedding) atTop atTop :=
    tendsto_atTop.2 fun F ↦ (eventually_ge_atTop (F.map σ.symm.toEmbedding)).mono fun F' hF k hk ↦
      mem_map.2 ⟨σ.symm k, hF (mem_map_of_mem _ hk), σ.apply_symm_apply k⟩
  have hgA : ∀ t, Commute (phase g t) (A' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := fun t ↦ by
    have h1 : IsClosed {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) | phase g t * B = B * phase g t} :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    refine h1.closure_subset_iff.2 (fun B hB ↦ ?_) (Metric.mem_closure_iff.2 fun ε hε ↦ by
      obtain ⟨Y, B, hB, hAB⟩ := exists_norm_sub_lt h𝔄 A'.property hε
      exact ⟨B, ⟨Y, hB⟩, by rwa [dist_eq_norm]⟩ :
        (A' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ closure {B | ∃ Y, B ∈ 𝔄.region Y})
    obtain ⟨Y, hB⟩ := hB
    exact hg Y B hB t
  refine tendsto_nhds_unique ((tendsto_limitDynamics h𝔄 hΦ hd t A).const_mul C)
    ((((tendsto_limitDynamics h𝔄 hΦ hd t A').comp hmap).mul_const C).congr fun F ↦ ?_)
  refine (semiconjBy_heisenberg_of_shift (d := d) (g := g) _ _ hCd (fun t ψ ↦ ?_) (fun ψ ↦ ?_) h
    (fun t ψ ↦ DFunLike.congr_fun (hgA t).eq ψ) t).symm
  · have h1 : Commute (phase g t) (Φ.hamiltonianOn (F.map σ.toEmbedding)) :=
      Commute.sum_right _ _ _ fun k _ ↦ hg _ _ (Φ.mem k) t
    exact DFunLike.congr_fun h1.eq ψ
  · have h1 : C * Φ.hamiltonianOn F = Φ.hamiltonianOn (F.map σ.toEmbedding) * C := by
      rw [Interaction.hamiltonianOn, Interaction.hamiltonianOn, mul_sum, sum_map, sum_mul]
      exact sum_congr rfl fun k _ ↦ hC k
    exact DFunLike.congr_fun h1 ψ

end LGT

end
