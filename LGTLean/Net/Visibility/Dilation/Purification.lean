/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Slices

/-!
# An orthogonal pair of joint vectors with the same environment state

Let `e : T × R ≃ Z` identify pairs of a system label and an environment label with joint labels,
and write `slice e v r ∈ ℂᵀ` for the component of a joint vector `v` at the environment label `r`.
For a subspace `W` of `ℂᵀ` the weight of `v` in `W ⊗ ℂᴿ` is

    mass e W v = ∑ r, ‖P_W (slice e v r)‖ ^ 2,

the probability of `W` in the reduced state of `v` on the system.

If this weight is positive and `W` has dimension at least two, there are unit vectors `u` and `w`,
with all components in `W` and with the same reduced state on the environment
(`Partners e W u w`), such that `‖⟪v, u⟫‖ ^ 2 = mass e W v` and `⟪v, w⟫ = 0`. The reduced state of
`v` on the system may be mixed, of any rank.

The vector `u` is the normalized projection of `v` to `W ⊗ ℂᴿ`. The vector `w` is the image of `u`
under a unitary of `W` with vanishing expectation in `u`, and a vector of `W ⊗ ℂᴿ` orthogonal to
`u` is orthogonal to `v`.

## Main definitions

* `ManyBody.Visibility.Dilation.mass`: the weight in `W ⊗ ℂᴿ`.

## Main results

* `ManyBody.Visibility.Dilation.partner`: an orthogonal partner of a vector with components in
  `W`.
* `ManyBody.Visibility.Dilation.maximizer`: the normalized projection to `W ⊗ ℂᴿ`.
* `ManyBody.Visibility.Dilation.witnesses`: the pair `u`, `w`.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {T R Z : Type} [Fintype T] [Fintype R] [Fintype Z]
  {W : Submodule ℂ (EuclideanSpace ℂ T)}
  {e : T × R ≃ Z} {v w : EuclideanSpace ℂ Z}

local notation "ℍ" => EuclideanSpace ℂ T
local notation "ℙ" => EuclideanSpace ℂ Z

/-- The sum of `‖P_W (slice e v r)‖ ^ 2` over the environment labels `r`. For a unit vector `v` it
is the probability of `W` in the reduced state on the system. -/
def mass (e : T × R ≃ Z) (W : Submodule ℂ ℍ) (v : ℙ) :=
  ∑ r, ‖W.starProjection (slice e v r)‖ ^ 2

omit [Fintype R] in
/-- Let `W` have dimension at least two and let all components of `v` lie in `W`. Then there is a
vector `w`, orthogonal to `v`, with components in `W` and with the same reduced state on the
environment. -/
theorem partner [Finite R] (hd : 1 < Module.finrank ℂ W) (hv : ∀ i, slice e v i ∈ W) :
    ∃ w, Partners e W v w ∧ ⟪v, w⟫_ℂ = 0 := by
  let _ := Fintype.ofFinite R
  let x : R → W := fun i ↦ ⟨slice e v i, hv i⟩
  obtain ⟨U, hu⟩ := twist hd x
  refine ⟨collect e fun i ↦ (U (x i)).val, ⟨hv, ?_, ?_⟩, ?_⟩
  · intro i
    rw [slice_collect]
    exact (U (x i)).property
  · intro i j
    rw [slice_collect, slice_collect]
    exact (U.inner_map_map (x i) (x j)).symm
  rw [split_inner e]
  simp only [slice_collect]
  exact hu

private theorem normalize {v x : ℙ} (hx : x ≠ 0) (he : ⟪v, x⟫_ℂ = ⟪x, x⟫_ℂ) :
    ‖⟪v, (‖x‖ : ℂ)⁻¹ • x⟫_ℂ‖ = ‖x‖ := by
  rw [inner_smul_right, he, inner_self_eq_norm_sq_to_K, norm_mul]
  change ‖(‖x‖ : ℂ)⁻¹‖ * ‖(‖x‖ : ℂ) ^ 2‖ = _
  rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_mul]

/-- If the weight of `v` in `W ⊗ ℂᴿ` is positive, there is a unit vector `u` with components in
`W` and `‖⟪v, u⟫‖ ^ 2 = mass e W v`, such that every vector with components in `W` that is
orthogonal to `u` is also orthogonal to `v`. The dimension of `W` may be one. -/
theorem maximizer (hp : 0 < mass e W v) :
    ∃ u, (∀ r, slice e u r ∈ W) ∧ ‖u‖ = 1 ∧ ‖⟪v, u⟫_ℂ‖ ^ 2 = mass e W v ∧
      ∀ w, (∀ r, slice e w r ∈ W) → ⟪u, w⟫_ℂ = 0 → ⟪v, w⟫_ℂ = 0 := by
  let x := collect e (fun r ↦ W.starProjection (slice e v r))
  have hm : ‖x‖ ^ 2 = mass e W v := collect_sq _ _
  have hx : x ≠ 0 := by
    rw [← hm] at hp
    exact fun h ↦ by simp [h] at hp
  have hi (y : ℙ) (hy : ∀ r, slice e y r ∈ W) : ⟪v, y⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [split_inner e, split_inner e x]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [show slice e x r = _ from slice_collect _ _, ← sub_eq_zero, ← inner_sub_left]
    exact W.starProjection_inner_eq_zero _ _ (hy r)
  have hmem (r) : slice e x r ∈ W := by
    unfold x
    rw [slice_collect]
    exact W.starProjection_apply_mem _
  let u := (‖x‖ : ℂ)⁻¹ • x
  have hn : ‖u‖ = 1 := by simp [u, norm_smul, hx]
  refine ⟨u, fun r ↦ W.smul_mem _ (hmem r), hn,
    (congrArg (· ^ 2) (normalize hx (hi _ hmem))).trans hm, ?_⟩
  intro w hw ho
  rw [hi w hw]
  rw [show u = (‖x‖ : ℂ)⁻¹ • x from rfl, inner_smul_left, mul_eq_zero] at ho
  exact ho.resolve_left (by simp [hx])

/-- Let `W` have dimension at least two and let the weight of `v` in `W ⊗ ℂᴿ` be positive. Then
there are unit vectors `u` and `w` with components in `W` and the same reduced state on the
environment, such that `‖⟪v, u⟫‖ ^ 2 = mass e W v` and `⟪v, w⟫ = 0`. -/
theorem witnesses (hd : 1 < Module.finrank ℂ W) (hp : 0 < mass e W v) :
    ∃ u w, Partners e W u w ∧ ‖u‖ = 1 ∧ ‖w‖ = 1 ∧
      ‖⟪v, u⟫_ℂ‖ ^ 2 = mass e W v ∧ ⟪v, w⟫_ℂ = 0 := by
  obtain ⟨u, hu, hn, hm, hv⟩ := maximizer hp
  obtain ⟨w, hw, ho⟩ := partner hd hu
  exact ⟨u, w, hw, hn, hw.norm_eq.symm.trans hn, hm, hv _ hw.right ho⟩

end ManyBody.Visibility.Dilation

end
