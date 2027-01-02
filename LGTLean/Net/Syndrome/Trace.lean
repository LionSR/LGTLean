/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Column
import LGTLean.Net.SpectralSubspace

/-!
# Probabilities of spectral and joint events

To compute a subspace probability it suffices to classify each
basis vector as either inside or orthogonal.

These finite-system lemmas belong with measurement in QICLean once
the subspace and weight interfaces settle.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

variable {n ι J : Type*} [Fintype n] [DecidableEq n]
  {U A ρ : Matrix n n ℂ} {v : EuclideanSpace ℂ n} {S : Set ℝ} {a : ℝ}

local notation "ℋ" => EuclideanSpace ℂ n

open LGT

theorem event (hu : U * Uᴴ = 1) (ρ : Matrix n n ℂ) (W : Submodule ℂ ℋ)
    (p : n → Prop) [DecidablePred p]
    (hy : ∀ i, p i → ket U i ∈ W) (hn : ∀ i, ¬p i → ket U i ∈ Wᗮ) :
    (W.starProjectionMatrix * ρ).trace.re = ∑ i with p i, prob U ρ i := by
  rw [trace_eq hu ρ (c := fun i ↦ if p i then 1 else 0)]
  · simp [sum_filter, ite_mul]
  intro i
  rw [Submodule.toEuclideanLin_starProjectionMatrix]
  change W.starProjection (ket U i) = _
  by_cases h : p i
  · rw [ite_eq_left h, Complex.ofReal_one, one_smul]
    exact W.starProjection_eq_self_iff.2 (hy i h)
  rw [ite_eq_right h, Complex.ofReal_zero, zero_smul]
  exact W.starProjection_apply_eq_zero_iff.2 (hn i h)

theorem spectral (hu : U * Uᴴ = 1) (ρ : Matrix n n ℂ) {H : Module.End ℂ ℋ}
    (h : H.IsSymmetric) {c : n → ℝ} (he : ∀ i, H (ket U i) = (c i : ℂ) • ket U i)
    (S : Set ℝ) [DecidablePred (· ∈ S)] :
    ((spectralSubspace H S).starProjectionMatrix * ρ).trace.re =
      ∑ i with c i ∈ S, prob U ρ i := by
  apply event hu ρ _ (fun i ↦ c i ∈ S)
  · exact fun i hi ↦ eigenspace_le_spectralSubspace hi (Module.End.mem_eigenspace_iff.2 (he i))
  exact fun i hi ↦ (Submodule.mem_orthogonal' _ _).2 fun _ hx ↦
    inner_eq_zero_of_mem_spectralSubspace h hi (he i) hx

end ManyBody.Syndrome

end
