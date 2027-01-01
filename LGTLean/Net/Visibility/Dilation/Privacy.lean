/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Blocks

/-!
# Testing with unrestricted access to the environment

For fixed marginal on that environment the physical test sees no
logical information if all of its blocks have scalar compression.
This property does not require the full joint compression to be scalar.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {X F : V → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {S K : Finset V} {A : I → Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))} {ε : ℝ} {δ : I → ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)
local notation "𝕋" => Config (fun i ↦ X i × F i)

/-- A contraction outside `K` cannot distinguish partners to
advantage greater than `ε`, even with the environment available. -/
def Private (X : V → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (W : Submodule ℂ (EuclideanSpace ℂ (Config X))) (K : Finset V) (ε : ℝ) : Prop :=
  ∀ {R Z : Type} [Fintype R] [Fintype Z] [DecidableEq Z]
    (e : Config X × R ≃ Z) (v w : EuclideanSpace ℂ Z), Partners e W v w → ‖v‖ = 1 →
    ∀ (O : Matrix Z Z ℂ), ‖O‖ ≤ 1 →
    ∀ S : Finset V, Disjoint S K → (∀ r s, block e O r s ∈ supportedOperators X S) →
    (⟪w, toEuclideanLin O w⟫_ℂ).re ≤ (⟪v, toEuclideanLin O v⟫_ℂ).re + ε

theorem Private.of_scalar
    (h : ∀ S, Disjoint S K → ∀ O ∈ supportedOperators X S, ScalarCompression W O 0) :
    Private X W K 0 := by
  intro R Z _ _ _ e v w hp _ O _ S hd hs
  rw [add_zero, block_inner e, block_inner e O v]
  apply le_of_eq
  apply congrArg Complex.re
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  obtain ⟨z, hz⟩ := h S hd _ (hs r s)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hz
  rw [hz _ (hp.left r) _ (hp.left s), hz _ (hp.right r) _ (hp.right s), hp.gram]

theorem Private.sites (h : Private X W K ε) {v w : EuclideanSpace ℂ 𝕋}
    (hp : Partners (pair X F) W v w) (hv : ‖v‖ = 1)
    {O : Matrix 𝕋 𝕋 ℂ} (ho : ‖O‖ ≤ 1) (hs : O ∈ supportedOperators (fun i ↦ X i × F i) S)
    (hd : Disjoint S K) :
    (⟪w, toEuclideanLin O w⟫_ℂ).re ≤ (⟪v, toEuclideanLin O v⟫_ℂ).re + ε :=
  h _ _ _ hp hv O ho S hd (block_mem hs)

end ManyBody.Visibility.Dilation

end
