/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Thermal.MutualInformation

/-!
# The mean energy of an unbounded diagonal term in a thermal state

Let `H = ε + W` be a Hamiltonian with a diagonal part `ε`, for which no bound is known, and a
bounded part `W`: in a lattice gauge theory `ε` is the electric energy and `W` the energy of the
plaquettes and of the hopping. The mean value of `ε` in the Gibbs state is bounded by

`⟨ε⟩ / 2 ≤ ε(x₀) + 2 ‖W‖ + log ∑_x e^{-ε(x) / 2}`

for every basis vector `x₀` (`LGT.Thermal.sum_constrainedGibbs_mul_le`), also in the presence of a
constraint. The proof compares the free energies of `H` and of `ε / 2`: the entropy of the Gibbs
state is `⟨H⟩ + log Z(H)`, and at most `⟨ε / 2⟩ + log Z(ε / 2)`. The bound does not depend on the
size of `ε`, so it is uniform in a cutoff on the electric flux.

If the sum over the basis vectors is a product over the sites, the bound is a sum over the sites:
`LGT.Thermal.log_sum_exp_neg_sum`.

The file mentions no gauge theory and moves to QICLean with the other files on Gibbs states.
-/

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace LGT

namespace Thermal

section Gibbs

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem trace_exp_neg_diagonal (ε : n → ℝ) :
    (NormedSpace.exp (-(diagonal fun x ↦ (ε x : ℂ)))).trace.re = ∑ x, Real.exp (-ε x) := by
  have h : -(diagonal fun x ↦ (ε x : ℂ)) = diagonal fun x ↦ ((-ε x : ℝ) : ℂ) := by
    ext x y
    by_cases hxy : x = y <;> simp [hxy]
  rw [h, exp_diagonal, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Complex.ofReal_re]

theorem re_trace_mul_diagonal (σ : Matrix n n ℂ) (ε : n → ℝ) :
    (σ * diagonal fun x ↦ (ε x : ℂ)).trace.re = ∑ x, (σ x x).re * ε x := by
  rw [trace, Complex.re_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by simp

theorem re_trace_mul_le {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1)
    (W : Matrix n n ℂ) : (σ * W).trace.re ≤ ‖W‖ := by
  have h := hσ.norm_trace_mul_le W
  rw [htr, Complex.one_re, one_mul] at h
  exact (Complex.re_le_norm _).trans h

/-- **The mean value of the diagonal part of a Hamiltonian** in its Gibbs state. -/
theorem sum_gibbs_mul_le {ε : n → ℝ} {W : Matrix n n ℂ} (hW : W.IsHermitian) (x₀ : n) :
    ∑ x, (gibbs ((diagonal fun x ↦ (ε x : ℂ)) + W) x x).re * ε x ≤
      2 * (ε x₀ + 2 * ‖W‖ + Real.log (∑ x, Real.exp (-(ε x / 2)))) := by
  have hN : Nonempty n := ⟨x₀⟩
  have hd (f : n → ℝ) : (diagonal fun x ↦ (f x : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun x ↦ Complex.conj_ofReal _)
  have hH := (hd ε).add hW
  set ρ := gibbs ((diagonal fun x ↦ (ε x : ℂ)) + W)
  have h1 := entropy_gibbs hH
  have h2 := entropy_sub_le_log_trace (hd fun x ↦ ε x / 2) (posDef_gibbs hH).posSemidef
    (trace_gibbs hH)
  have hσ : (single x₀ x₀ (1 : ℂ)).PosSemidef := by
    rw [← diagonal_single]
    refine posSemidef_diagonal_iff.2 fun x ↦ ?_
    by_cases h : x = x₀
    · subst h
      simp
    · simp [h]
  have hσ1 : (single x₀ x₀ (1 : ℂ)).trace = 1 := trace_single_eq_same _ _
  have h3 := entropy_sub_le_log_trace hH hσ hσ1
  have h4 := vonNeumannEntropy_nonneg_of_posSemidef_trace_one hσ hσ1
  have h5 : (single x₀ x₀ (1 : ℂ) * W).trace.re ≤ ‖W‖ := re_trace_mul_le hσ hσ1 W
  have h6 : -(ρ * W).trace.re ≤ ‖W‖ := by
    have := re_trace_mul_le (posDef_gibbs hH).posSemidef (trace_gibbs hH) (-W)
    rwa [Matrix.mul_neg, trace_neg, Complex.neg_re, norm_neg] at this
  have h7 : ∑ x, (single x₀ x₀ (1 : ℂ) x x).re * ε x = ε x₀ := by
    rw [Finset.sum_eq_single x₀ (fun x _ h ↦ by simp [h.symm]) (by simp)]
    simp
  rw [h1, trace_exp_neg_diagonal, re_trace_mul_diagonal, Matrix.mul_add, trace_add, Complex.add_re,
    re_trace_mul_diagonal] at h2
  rw [Matrix.mul_add, trace_add, Complex.add_re, re_trace_mul_diagonal, h7] at h3
  have h8 : ∑ x, (ρ x x).re * (ε x / 2) = (∑ x, (ρ x x).re * ε x) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h8] at h2
  linarith

/-- **The mean value of the diagonal part of a Hamiltonian** in its Gibbs state with a constraint.
The basis vector `x₀` obeys the constraint; the sum on the right-hand side is over all basis
vectors. -/
theorem sum_constrainedGibbs_mul_le {C : n → Prop} [DecidablePred C] {ε : n → ℝ}
    {W : Matrix n n ℂ} (hW : W.IsHermitian) {x₀ : n} (hx₀ : C x₀) :
    ∑ x, (constrainedGibbs C ((diagonal fun x ↦ (ε x : ℂ)) + W) x x).re * ε x ≤
      2 * (ε x₀ + 2 * ‖W‖ + Real.log (∑ x, Real.exp (-(ε x / 2)))) := by
  have h1 : ((diagonal fun x ↦ (ε x : ℂ)) + W).submatrix (Subtype.val : {x // C x} → n)
      Subtype.val = (diagonal fun x : {x // C x} ↦ (ε x.1 : ℂ)) +
        W.submatrix Subtype.val Subtype.val := by
    rw [submatrix_add, Pi.add_apply, Pi.add_apply, submatrix_diagonal _ _ Subtype.val_injective]
    rfl
  have h2 := sum_gibbs_mul_le (ε := fun x : {x // C x} ↦ ε x.1)
    (hW.submatrix (Subtype.val : {x // C x} → n)) ⟨x₀, hx₀⟩
  have h3 : ∑ x, (constrainedGibbs C ((diagonal fun x ↦ (ε x : ℂ)) + W) x x).re * ε x =
      ∑ x : {x // C x}, (gibbs ((diagonal fun x : {x // C x} ↦ (ε x.1 : ℂ)) +
        W.submatrix Subtype.val Subtype.val) x x).re * ε x.1 := by
    rw [sum_eq_sum_subtype (p := C) fun x hx ↦ by
      rw [constrainedGibbs_apply_eq_zero (.inl hx), Complex.zero_re, zero_mul]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [constrainedGibbs, extend_apply Subtype.val_injective, h1]
  have h4 : ∑ x : {x // C x}, Real.exp (-(ε x.1 / 2)) ≤ ∑ x, Real.exp (-(ε x / 2)) := by
    rw [← Finset.sum_subtype (Finset.univ.filter C) (by simp) fun x ↦ Real.exp (-(ε x / 2))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ (Real.exp_pos _).le
  have h5 : 0 < ∑ x : {x // C x}, Real.exp (-(ε x.1 / 2)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨x₀, hx₀⟩, Finset.mem_univ _⟩
  rw [h3]
  refine h2.trans ?_
  gcongr
  exact norm_submatrix_le_of_injective Subtype.val_injective W

end Gibbs

section Product

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]

/-- **The partition function of a sum of terms on single sites** is a product. -/
theorem log_sum_exp_neg_sum (φ : (v : V) → X v → ℝ) (hX : ∀ v, Nonempty (X v)) :
    Real.log (∑ σ : (v : V) → X v, Real.exp (-∑ v, φ v (σ v))) =
      ∑ v, Real.log (∑ x, Real.exp (-φ v x)) := by
  have h (v : V) : ∑ x, Real.exp (-φ v x) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  rw [← Real.log_prod fun v _ ↦ h v, Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [← Finset.sum_neg_distrib, Real.exp_sum]

end Product

end Thermal

end LGT
