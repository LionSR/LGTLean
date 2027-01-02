/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Kernel
import LGTLean.Net.Visibility.Average

/-!
# Overlaps of a unitary column with a subspace that local tests do not resolve

Let `V` be a finite set of sites and `Config X` the product basis of configurations. Let `W` be a
subspace of dimension at least two, `U` a unitary matrix and `a` a configuration. The column
`U e_a` is the output of the unitary on the basis state `a`. For a set `S` of sites, `reject a S`
is the projection onto the configurations that differ from `a` somewhere on `S`, and
`U (reject a S) Uᴴ` is the corresponding test on the output.

Let `R j`, `j ∈ I`, be finitely many sets of sites such that every site lies in at least `m` of
them. Assume that the test for `R j` compresses on `W` to a scalar up to an error `δ j`
(`ScalarCompression`: for some `z`, `‖⟪x, O y⟫ - z ⟪x, y⟫‖ ≤ δ j ‖x‖ ‖y‖` for all `x, y ∈ W`).
Then every unit vector `v ∈ W` satisfies

    m ≤ |I| (1 - ‖⟪U e_a, v⟫‖ ^ 2) + 2 ∑ j, δ j.

Proof: `W` contains a unit vector `w` orthogonal to `U e_a`. The tests have almost the same
expectation in `v` and in `w`, and the tests in `w` have total weight at least `m`, because `Uᴴ w`
has no component on `a`.

## Main results

* `ManyBody.Visibility.compare`: nearly scalar operators have nearly equal expectations on `W`.
* `ManyBody.Visibility.column`: the bound on the overlap, in which `⟪U e_a, v⟫` is written as the
  coordinate `a` of `Uᴴ v`.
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

/-- If `O` compresses on `W` to a scalar up to the error `ε`, then its expectations in two unit
vectors of `W` differ by at most `2 ε`. -/
theorem compare (h : ScalarCompression W O ε)
    (hv : v ∈ W) (hw : w ∈ W) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) :
    (⟪w, toEuclideanLin O w⟫_ℂ).re ≤ (⟪v, toEuclideanLin O v⟫_ℂ).re + 2 * ε := by
  obtain ⟨a, ha⟩ := h
  have h1 := (Complex.abs_re_le_norm _).trans (ha _ hv _ hv)
  have h2 := (Complex.abs_re_le_norm _).trans (ha _ hw _ hw)
  rw [inner_self_eq_norm_sq_to_K, nv, mul_one, mul_one, Complex.sub_re, abs_le] at h1
  rw [inner_self_eq_norm_sq_to_K, nw, mul_one, mul_one, Complex.sub_re, abs_le] at h2
  linarith

/-- The weight of the configurations of `Uᴴ v` that differ from `a` on `S` is the expectation in
`v` of the test `U (reject a S) Uᴴ`. -/
theorem loss_pull (U : Matrix 𝒳 𝒳 ℂ) (a : 𝒳) (S : Finset V) (v : ℋ) :
    loss a S (toEuclideanLin Uᴴ v) =
      (⟪v, toEuclideanLin (U * reject a S * Uᴴ) v⟫_ℂ).re := by
  rw [loss_eq, ← inner_conjugate, star_eq_conjTranspose, conjTranspose_conjTranspose]

/-- Let `W` have dimension at least two, let `U` be unitary, and let every site lie in at least
`m` of the sets `R j`, `j ∈ I`. If the test `U (reject a (R j)) Uᴴ` compresses on `W` to a scalar
up to the error `δ j` for every `j`, then every unit vector `v ∈ W` satisfies
`m ≤ |I| (1 - ‖(Uᴴ v) a‖ ^ 2) + 2 ∑ j, δ j`. -/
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
