/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.State
import LGTLean.Reduction.LocalStability

/-!
# Correlations in time above a gapped ground state

Let `H = d + V` on `ℓ²(X)`, with an unbounded diagonal term `d` and a bounded self-adjoint operator
`V`, and let `ψ` be a normalized ground state with the gap `m`
(`LGT.FluxTail.IsGappedGroundState`), where the gap is tested on finitely supported functions only.
This file states the gap in terms of the mean values in `ψ` and the dynamics `τ_t`, a form that
makes sense in infinite volume.

* `|∫ f(t) (⟨ψ, A τ_t(B) ψ⟩ - ⟨ψ, A ψ⟩ ⟨ψ, B ψ⟩) dt| ≤ ε ‖A‖ ‖B‖` for every integrable `f` with
  `|∫ f(t) e^{i t a} dt| ≤ ε` for all `a ≥ m`
  (`LGT.FluxTail.IsGappedGroundState.hasGap`, `ManyBody.HasGap`). In the same way
  `|∫ f(t) (⟨φ, τ_t(B) ψ⟩ - ⟨ψ, B ψ⟩ ⟨φ, ψ⟩) dt| ≤ ε ‖φ‖ ‖B‖` for every vector `φ`
  (`LGT.FluxTail.IsGappedGroundState.norm_integral_inner_heisenberg_sub_le`).
* `⟨ψ, A* [H, A] ψ⟩ ≥ m (⟨ψ, A* A ψ⟩ - |⟨ψ, A ψ⟩|²)` for the bounded operators `A` with a bounded
  commutator `[d, A]` (`LGT.FluxTail.IsGappedGroundState.mul_variance_le`).

*The argument.* The Hamiltonian `H' = H + m |ψ⟩⟨ψ|` has the least energy `E + m`, and its dynamics
agrees with that of `H` on the vectors orthogonal to `ψ`. The two statements are
`LGT.norm_integral_inner_propagator_le` and `LGT.nonneg_commutator_of_eigen` for `H'`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`. That a gap is
equivalent to such conditions is standard; the forms here and the proofs are the library's own.

## Main results

* `LGT.FluxTail.IsGappedGroundState.hasGap` — **the gap in terms of the dynamics**.
* `LGT.FluxTail.IsGappedGroundState.mul_variance_le` — **the gap in terms of commutators**.
-/

open Filter InnerProductSpace ManyBody MeasureTheory Topology
open scoped ComplexConjugate ComplexOrder lp

noncomputable section

namespace LGT

open UniformTrotter

namespace FluxTail

variable {X : Type*} {d : X → ℝ} {V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {ψ : ℓ²(X, ℂ)} {E m : ℝ}

/-- The operator `V + m |ψ⟩⟨ψ|`. -/
private def liftGround (V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) (m : ℝ) :
    ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  V + (m : ℂ) • rankOne ℂ ψ ψ

private theorem liftGround_apply (φ : ℓ²(X, ℂ)) :
    liftGround V ψ m φ = V φ + (m : ℂ) • inner ℂ ψ φ • ψ :=
  rfl

private theorem isSelfAdjoint_liftGround (hV : IsSelfAdjoint V) :
    IsSelfAdjoint (liftGround V ψ m) :=
  hV.add (IsSelfAdjoint.smul (Complex.conj_ofReal m)
    (isPositive_rankOne_self (𝕜 := ℂ) ψ).isSelfAdjoint)

/-- With the energy `m` added to the ground state, the least energy is `E + m`. -/
private theorem IsGappedGroundState.liftGround (h : IsGappedGroundState d V ψ E m) :
    IsGappedGroundState d (liftGround V ψ m) ψ (E + m) 0 where
  norm_eq_one := h.norm_eq_one
  eigen x := by
    have h1 : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
    rw [liftGround_apply, h1, one_smul, lp.coeFn_add, Pi.add_apply, ← add_assoc, h.eigen x]
    change _ + (m : ℂ) * ψ x = _
    push_cast
    ring
  gap y hy hy' := by
    rw [liftGround_apply, hy', zero_smul, smul_zero, add_zero, add_zero]
    exact h.gap y hy hy'

private theorem IsGappedGroundState.le_energy (h : IsGappedGroundState d V ψ E m)
    (hV : IsSelfAdjoint V) (y : ℓ²(X, ℂ)) (hy : y ∈ trialStates (Set.univ : Set X)) :
    (E + m) * ‖y‖ ^ 2 ≤ energy d (FluxTail.liftGround V ψ m) y :=
  h.liftGround.mul_norm_sq_le_energy (isSelfAdjoint_liftGround hV) le_rfl hy.1

/-- The dynamics on the orthogonal complement of the ground state does not see the added energy. -/
private theorem IsGappedGroundState.propagator_liftGround (h : IsGappedGroundState d V ψ E m)
    (hV : IsSelfAdjoint V) {χ : ℓ²(X, ℂ)} (hχ : inner ℂ ψ χ = (0 : ℂ)) (t : ℝ) :
    propagator d (isSelfAdjoint_liftGround (ψ := ψ) (m := m) hV) t χ = propagator d hV t χ := by
  have hψ : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  -- the projection on the orthogonal complement
  let Q : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := 1 - rankOne ℂ ψ ψ
  have hQ : ∀ φ, Q φ = φ - inner ℂ ψ φ • ψ := fun _ ↦ rfl
  have hcl : IsClosed {φ : ℓ²(X, ℂ) | propagator d (isSelfAdjoint_liftGround (ψ := ψ) (m := m) hV) t
      (Q φ) = propagator d hV t (Q φ)} :=
    isClosed_eq ((propagator d _ t).continuous.comp Q.continuous)
      ((propagator d hV t).continuous.comp Q.continuous)
  suffices h1 : propagator d (isSelfAdjoint_liftGround (ψ := ψ) (m := m) hV) t (Q χ) =
      propagator d hV t (Q χ) by
    rwa [hQ, hχ, zero_smul, sub_zero] at h1
  refine hcl.closure_subset_iff.2 ?_ (IsMul.dense_domain d χ)
  rintro φ ⟨φ', hφ⟩
  -- the solution for a vector in the domain
  set η := φ' + V φ - inner ℂ ψ φ • (E : ℂ) • ψ with hη
  have h1 : ∀ x, η x = d x * Q φ x + V (Q φ) x := fun x ↦ by
    rw [hQ, map_sub, map_smul]
    change φ' x + V φ x - inner ℂ ψ φ * ((E : ℂ) * ψ x) =
      d x * (φ x - inner ℂ ψ φ * ψ x) + (V φ x - inner ℂ ψ φ * V ψ x)
    rw [hφ x]
    linear_combination (inner ℂ ψ φ) * h.eigen x
  have h2 : ∀ s, inner ℂ ψ (propagator d hV s (Q φ)) = (0 : ℂ) := fun s ↦ by
    have h3 : inner ℂ ψ (Q φ) = (0 : ℂ) := by
      rw [hQ, inner_sub_right, inner_smul_right, hψ, mul_one, sub_self]
    have h4 := (propagator d hV (-s)).inner_map_map ψ (propagator d hV s (Q φ))
    rw [← propagator_add, neg_add_cancel, propagator_zero, propagator_apply_of_eigen hV h.eigen,
      inner_smul_left, h3, mul_zero] at h4
    exact h4.symm
  have h3 := eq_propagator (d := d) (isSelfAdjoint_liftGround (ψ := ψ) (m := m) hV)
    (hasDerivAt_propagator hV h1) (fun s x ↦ by
      rw [propagator_apply_of_domain hV h1, liftGround_apply, h2, zero_smul, smul_zero,
        add_zero]) t
  rw [propagator_zero] at h3
  exact h3.symm

/-- **The gap for the evolution of a vector.** Let `ψ` be a ground state of `d + V` with the gap `m`.
For every vector `φ`, every bounded operator `B` and every integrable `f` with
`|∫ f(t) e^{i t a} dt| ≤ ε` for all `a ≥ m`,
`|∫ f(t) (⟨φ, τ_t(B) ψ⟩ - ⟨ψ, B ψ⟩ ⟨φ, ψ⟩) dt| ≤ ε ‖φ‖ ‖B‖`. -/
theorem IsGappedGroundState.norm_integral_inner_heisenberg_sub_le [Countable X]
    (h : IsGappedGroundState d V ψ E m) (hV : IsSelfAdjoint V) (φ : ℓ²(X, ℂ))
    (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {f : ℝ → ℂ} {ε : ℝ} (hf : Integrable f)
    (hf0 : ∀ a : ℝ, m ≤ a → ‖∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I)‖ ≤ ε) :
    ‖∫ t, f t * (inner ℂ φ (heisenberg d hV t B ψ) - inner ℂ ψ (B ψ) * inner ℂ φ ψ)‖ ≤
      ε * (‖φ‖ * ‖B‖) := by
  have hψ : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  set χ := B ψ - inner ℂ ψ (B ψ) • ψ with hχ
  have h1 : inner ℂ ψ χ = (0 : ℂ) := by
    rw [hχ, inner_sub_right, inner_smul_right, hψ, mul_one, sub_self]
  have h1' : inner ℂ χ ψ = (0 : ℂ) := by rw [← inner_conj_symm, h1, map_zero]
  have h2 : ‖χ‖ ≤ ‖B‖ := by
    have h3 := norm_add_sq (𝕜 := ℂ) χ (inner ℂ ψ (B ψ) • ψ)
    rw [hχ, sub_add_cancel, ← hχ, inner_smul_right, h1', mul_zero, map_zero, mul_zero,
      add_zero] at h3
    have h4 : ‖χ‖ ≤ ‖B ψ‖ := (abs_le_of_sq_le_sq' (by
      rw [h3]
      exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)).2
    exact h4.trans (by simpa [h.norm_eq_one] using B.le_opNorm ψ)
  have h4 : ∀ t, inner ℂ φ (heisenberg d hV t B ψ) - inner ℂ ψ (B ψ) * inner ℂ φ ψ =
      Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) *
        inner ℂ φ (propagator d hV (-t) χ) := fun t ↦ by
    have h9 : B ψ = χ + inner ℂ ψ (B ψ) • ψ := (sub_add_cancel _ _).symm
    have h10 : Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(-t * E) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring
    rw [heisenberg_apply_apply, propagator_apply_of_eigen hV h.eigen, map_smul, map_smul,
      inner_smul_right]
    conv_lhs => enter [1, 2]; rw [h9]
    rw [map_add, map_smul, propagator_apply_of_eigen hV h.eigen, inner_add_right, inner_smul_right,
      inner_smul_right]
    linear_combination (inner ℂ ψ (B ψ) * inner ℂ φ ψ) * h10
  have h5 : ∀ t, f t * (inner ℂ φ (heisenberg d hV t B ψ) - inner ℂ ψ (B ψ) * inner ℂ φ ψ) =
      f t * Complex.exp (((t * m : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-(t * (E + m)) : ℝ) : ℂ) * Complex.I) * inner ℂ φ
          (propagator d (isSelfAdjoint_liftGround (ψ := ψ) (m := m) hV) (-t) χ)) := fun t ↦ by
    have h6 : Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((t * m : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(t * (E + m)) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h4, h6, h.propagator_liftGround hV h1]
    ring
  have h6 : Continuous fun t : ℝ ↦ Complex.exp (((t * m : ℝ) : ℂ) * Complex.I) := by fun_prop
  have h7 := norm_integral_inner_propagator_le (isSelfAdjoint_liftGround (ψ := ψ) (m := m) hV)
    (h.le_energy hV) (f := fun t ↦ f t * Complex.exp (((t * m : ℝ) : ℂ) * Complex.I))
    (hf.mul_of_top_left (memLp_top_of_bound h6.aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ (Complex.norm_exp_ofReal_mul_I _).le))) (ε := ε) (fun a ha ↦ by
        refine le_of_eq_of_le (congrArg _ (integral_congr_ae (ae_of_all _ fun t ↦ ?_)))
          (hf0 (a + m) (le_add_of_nonneg_left ha))
        change f t * _ * _ = _
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring) φ χ
  simp only [← h5] at h7
  exact h7.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    ((norm_nonneg _).trans (hf0 m le_rfl)))

/-- **The gap in terms of the dynamics.** Let `ψ` be a ground state of `d + V` with the gap `m`. For
bounded operators `A` and `B` and every integrable `f` with `|∫ f(t) e^{i t a} dt| ≤ ε` for all
`a ≥ m`, `|∫ f(t) (⟨ψ, A τ_t(B) ψ⟩ - ⟨ψ, A ψ⟩ ⟨ψ, B ψ⟩) dt| ≤ ε ‖A‖ ‖B‖`. -/
theorem IsGappedGroundState.hasGap [Countable X] (h : IsGappedGroundState d V ψ E m)
    (hV : IsSelfAdjoint V) :
    HasGap (fun t A ↦ heisenberg d hV t A) (vectorFunctional ψ) m := by
  intro A B f ε hf hf0
  have h1 : ∀ χ : ℓ²(X, ℂ), inner ℂ ψ (A χ) = inner ℂ (star A ψ) χ := fun χ ↦
    (ContinuousLinearMap.adjoint_inner_left A χ ψ).symm
  have h2 : ∀ t, f t * (vectorFunctional ψ (A * heisenberg d hV t B) -
      vectorFunctional ψ A * vectorFunctional ψ B) = f t *
        (inner ℂ (star A ψ) (heisenberg d hV t B ψ) -
          inner ℂ ψ (B ψ) * inner ℂ (star A ψ) ψ) := fun t ↦ by
    change f t * (inner ℂ ψ (A (heisenberg d hV t B ψ)) - inner ℂ ψ (A ψ) * inner ℂ ψ (B ψ)) = _
    rw [h1, h1, mul_comm (inner ℂ ψ (B ψ))]
  simp only [h2]
  refine (h.norm_integral_inner_heisenberg_sub_le hV _ B hf hf0).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      ((norm_nonneg _).trans (hf0 m le_rfl)))
  simpa [h.norm_eq_one, norm_star] using (star A).le_opNorm ψ

/-- **The gap in terms of commutators.** Let `ψ` be a ground state of `H = d + V` with the gap `m`,
and let `A` be a bounded operator with a bounded commutator `D = [d, A]`. Then
`⟨ψ, A* [H, A] ψ⟩ ≥ m (⟨ψ, A* A ψ⟩ - |⟨ψ, A ψ⟩|²)`. In the inequality of complex numbers both sides
are real. -/
theorem IsGappedGroundState.mul_variance_le [DecidableEq X] (h : IsGappedGroundState d V ψ E m)
    (hV : IsSelfAdjoint V) {A D : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hD : IsDiagCommutator d A D) :
    m * (vectorFunctional ψ (star A * A) - ‖vectorFunctional ψ A‖ ^ 2) ≤
      vectorFunctional ψ (star A * (D + (V * A - A * V))) := by
  have h1 := nonneg_commutator_of_eigen (isSelfAdjoint_liftGround (ψ := ψ) (m := m) hV)
    (h.le_energy hV) h.liftGround.eigen hD
  rw [← sub_nonneg]
  refine h1.trans_eq ?_
  have h2 : ∀ C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), vectorFunctional ψ (star A * C) = inner ℂ (A ψ) (C ψ) :=
    fun C ↦ ContinuousLinearMap.adjoint_inner_right A ψ (C ψ)
  have h3 : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  have h4 : (D + (FluxTail.liftGround V ψ m * A - A * FluxTail.liftGround V ψ m)) ψ =
      (D + (V * A - A * V)) ψ + (m : ℂ) • (inner ℂ ψ (A ψ) • ψ - A ψ) := by
    change D ψ + (FluxTail.liftGround V ψ m (A ψ) - A (FluxTail.liftGround V ψ m ψ)) =
      D ψ + (V (A ψ) - A (V ψ)) + _
    rw [liftGround_apply, liftGround_apply, h3, one_smul, map_add, map_smul, smul_sub]
    abel
  rw [h2, h2, h2, h4, inner_add_right, inner_smul_right, inner_sub_right, inner_smul_right,
    vectorFunctional_apply, ← inner_conj_symm (A ψ) ψ, Complex.mul_conj']
  ring

end FluxTail

end LGT
