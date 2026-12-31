/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Kernel
import LGTLean.Net.Visibility.Average

/-!
# Testing a circuit column by many correctable regions

Choose a second code vector whose pullback has zero amplitude on
the preparation input. Correctability compares their test statistics,
and the counting estimate on the second vector bounds the desired
overlap. All tests can have different errors.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {S K : Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {U O : Matrix (Config X) (Config X) ℂ} {a : Config X}
  {v w : EuclideanSpace ℂ (Config X)} {m d : ℕ} {ε : ℝ}

local notation "𝒳" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

theorem compare (h : ScalarCompression W O ε)
    (hv : v ∈ W) (hw : w ∈ W) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) :
    (⟪w, toEuclideanLin O w⟫_ℂ).re ≤ (⟪v, toEuclideanLin O v⟫_ℂ).re + 2 * ε := by
  obtain ⟨a, ha⟩ := h
  have h1 := (Complex.abs_re_le_norm _).trans (ha _ hv _ hv)
  have h2 := (Complex.abs_re_le_norm _).trans (ha _ hw _ hw)
  rw [inner_self_eq_norm_sq_to_K, nv, mul_one, mul_one, Complex.sub_re, abs_le] at h1
  rw [inner_self_eq_norm_sq_to_K, nw, mul_one, mul_one, Complex.sub_re, abs_le] at h2
  linarith

theorem loss_pull (U : Matrix 𝒳 𝒳 ℂ) (a : 𝒳) (S : Finset V) (v : ℋ) :
    loss a S (toEuclideanLin Uᴴ v) =
      (⟪v, toEuclideanLin (U * reject a S * Uᴴ) v⟫_ℂ).re := by
  rw [loss_eq, ← inner_conjugate, star_eq_conjTranspose, conjTranspose_conjTranspose]

/-- The cost of excluding a fraction of the tests at every input
site. The estimate applies to each normalized code vector. -/
theorem column (hU : U ∈ unitaryGroup _ ℂ) (hW : 1 < Module.finrank ℂ W)
    (hv : v ∈ W) (nv : ‖v‖ = 1) (a : 𝒳) (R : I → Finset V)
    (hc : ∀ i, m ≤ (univ.filter fun j ↦ i ∈ R j).card) (δ : I → ℝ)
    (he : ∀ j, ScalarCompression W (U * reject a (R j) * Uᴴ) (δ j)) :
    (m : ℝ) ≤ Fintype.card I * (1 - ‖(toEuclideanLin Uᴴ v) a‖ ^ 2) + 2 * ∑ j, δ j := by
  obtain ⟨w, hw, nw, ha⟩ := zero_coordinate hW Uᴴ a
  rw [mul_sum]
  refine average hc ((norm_toEuclideanLin_of_unitary (Unitary.star_mem hU) v).trans nv)
    ((norm_toEuclideanLin_of_unitary (Unitary.star_mem hU) w).trans nw) ha (fun j ↦ 2 * δ j) ?_
  intro j
  rw [star_eq_conjTranspose, loss_pull, loss_pull]
  exact compare (he j) hv hw nv nw

end ManyBody.Visibility

end
