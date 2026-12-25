/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LiebRobinson
import LGTLean.Reduction.Propagator
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# The Heisenberg picture of an unbounded diagonal operator plus a bounded one

Let `H = d + V` on `ℓ²(X)`, `d : X → ℝ` an arbitrary function, unbounded in general, and `V` bounded
and self-adjoint, with the unitary group `U(t) = e^{-i t H}` of `LGTLean/Reduction/Propagator.lean`.
This file is about the evolution of bounded operators, `τ_t(A) = U(-t) A U(t)`
(`LGT.heisenberg`), a one-parameter group of `*`-automorphisms of the bounded operators.

The evolution is not differentiable in the operator norm, not even for `V = 0`, since `[d, A]` is
unbounded in general. The comparison of two evolutions with the same `d` does not see this: for
bounded self-adjoint `V` and `G`,

`‖τ^V_t(A) - τ^G_t(A)‖ ≤ ∫₀ᵗ ‖[V - G, τ^V_s(A)]‖ ds`

(`LGT.norm_heisenberg_sub_le`, for commutators bounded by a multiple of `|s|^n`). The derivative is
taken of the matrix elements `⟨U^V(s) U^G(-s) φ, A U^V(s) U^G(-s) ψ⟩` for `φ` and `ψ` in the domain
of `d`, where the unbounded term drops out. Two consequences are used for the propagation of local
operators:

* a part of `V` that commutes with the evolved operator does not act on it
  (`LGT.heisenberg_eq_of_commute`);
* an operator that commutes with `e^{i s d} V e^{-i s d}` for all `s` and with
  `e^{i t d} A e^{-i t d}` commutes with `τ_t(A)` (`LGT.commute_heisenberg`). With the commutant of
  an algebra in place of the operator this gives the locality of `τ_t(A)`.

For bounded `H` the evolution is `ManyBody.conjEvolution`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.phaseConj` — the evolution `e^{i t d} A e^{-i t d}` under the diagonal term alone.
* `LGT.heisenberg` — the evolution `τ_t(A) = e^{i t H} A e^{-i t H}`.

## Main results

* `LGT.heisenberg_add` — the group law.
* `LGT.norm_heisenberg_sub_le` — **the comparison of two evolutions with the same unbounded term**.
* `LGT.commute_heisenberg` — the operators that commute with an evolved operator.
* `LGT.semiconjBy_heisenberg` — the symmetries of the Hamiltonian.
-/

open scoped ENNReal ComplexConjugate lp NNReal
open Filter Topology

noncomputable section

namespace LGT

open FluxTail UniformTrotter Propagator

variable {X : Type*}

/-! ### Two estimates -/

/-- A function with a derivative bounded by `c |s|^n` changes by at most `c |t|^(n+1) / (n+1)`. -/
theorem norm_sub_le_of_norm_deriv_le_pow {𝓕 : Type*} [NormedAddCommGroup 𝓕] [NormedSpace ℝ 𝓕]
    {f f' : ℝ → 𝓕} (hf : ∀ s, HasDerivAt f (f' s) s) {c : ℝ} {n : ℕ}
    (h : ∀ s, ‖f' s‖ ≤ c * |s| ^ n) (t : ℝ) : ‖f t - f 0‖ ≤ c * (|t| ^ (n + 1) / (n + 1)) := by
  have key : ∀ {f f' : ℝ → 𝓕}, (∀ s, HasDerivAt f (f' s) s) → (∀ s, ‖f' s‖ ≤ c * |s| ^ n) →
      ∀ t, 0 ≤ t → ‖f t - f 0‖ ≤ c * (t ^ (n + 1) / (n + 1)) := by
    intro f f' hf h t ht
    have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ c * (s ^ (n + 1) / (n + 1))) (c * s ^ n) s :=
      fun s ↦ by
        refine (((hasDerivAt_pow (n + 1) s).div_const ((n : ℝ) + 1)).const_mul c).congr_deriv ?_
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (f := fun s ↦ f s - f 0) (B := fun s ↦ c * (s ^ (n + 1) / (n + 1))) (B' := fun s ↦ c * s ^ n)
      (fun s _ ↦ ((hf s).sub_const _).continuousAt.continuousWithinAt)
      (fun s _ ↦ ((hf s).sub_const _).hasDerivWithinAt) (by simp) hB
      (fun s hs ↦ (h s).trans_eq (by rw [abs_of_nonneg hs.1])) ⟨ht, le_rfl⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact key hf h t ht
  · have h1 := key (f := fun s ↦ f (-s)) (f' := fun s ↦ -f' (-s))
      (fun s ↦ by simpa [Function.comp_def] using (hf (-s)).scomp s (hasDerivAt_neg s))
      (fun s ↦ by simpa using h (-s)) (-t) (by linarith)
    rw [abs_of_nonpos ht]
    simpa using h1

/-- A bound of the matrix elements between the vectors of a dense set bounds the operator norm. -/
theorem opNorm_le_of_dense {𝓔 : Type*} [NormedAddCommGroup 𝓔] [InnerProductSpace ℂ 𝓔]
    {D : Set 𝓔} (hD : Dense D) {T : 𝓔 →L[ℂ] 𝓔} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ φ ∈ D, ∀ ψ ∈ D, ‖inner ℂ φ (T ψ)‖ ≤ C * (‖φ‖ * ‖ψ‖)) : ‖T‖ ≤ C := by
  have h1 : ∀ p : 𝓔 × 𝓔, ‖inner ℂ p.1 (T p.2)‖ ≤ C * (‖p.1‖ * ‖p.2‖) := by
    refine fun p ↦ (hD.prod hD).induction (P := fun p ↦ ‖inner ℂ p.1 (T p.2)‖ ≤ C * (‖p.1‖ * ‖p.2‖))
      (fun p hp ↦ h _ hp.1 _ hp.2) ?_ p
    exact isClosed_le (by fun_prop) (by fun_prop)
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hC fun x y hx hy ↦ ?_
  have h2 := h1 (y, x)
  rw [hx, hy, mul_one, mul_one, norm_inner_symm] at h2
  exact (Complex.re_le_norm _).trans h2

/-! ### The evolution under the diagonal term -/

/-- **The evolution under the diagonal term alone**, `e^{i t d} A e^{-i t d}`. -/
def phaseConj (d : X → ℝ) (t : ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  phase d (-t) * A * phase d t

variable (d : X → ℝ) {V G A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hV : IsSelfAdjoint V)
  (hG : IsSelfAdjoint G)

theorem phaseConj_apply (t : ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) :
    phaseConj d t A ψ = phase d (-t) (A (phase d t ψ)) :=
  rfl

theorem field_eq_smul_phaseConj (V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (t : ℝ) :
    field d V t = -Complex.I • phaseConj d t V :=
  rfl

theorem phaseConj_sum {ι : Type*} (F : Finset ι) (t : ℝ) (a : ι → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    phaseConj d t (∑ i ∈ F, a i) = ∑ i ∈ F, phaseConj d t (a i) := by
  simp only [phaseConj, Finset.mul_sum, Finset.sum_mul]

/-! ### The evolution of bounded operators -/

/-- **The Heisenberg evolution** `τ_t(A) = e^{i t H} A e^{-i t H}`, `H = d + V` with an arbitrary
function `d` and a bounded self-adjoint `V`, a `*`-automorphism of the bounded operators on
`ℓ²(X)`. -/
def heisenberg (t : ℝ) :
    (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ≃⋆ₐ[ℂ] (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :=
  (propagator d hV (-t)).conjStarAlgEquiv

theorem heisenberg_apply_apply (t : ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) :
    heisenberg d hV t A ψ = propagator d hV (-t) (A (propagator d hV t ψ)) := by
  rw [heisenberg, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, propagator_symm, neg_neg]

/-- The evolution depends only on the two parts of the Hamiltonian. -/
theorem heisenberg_congr {V V' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (h : V = V') (hV : IsSelfAdjoint V)
    (hV' : IsSelfAdjoint V') : heisenberg d hV = heisenberg d hV' := by
  subst h
  rfl

theorem norm_heisenberg (t : ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : ‖heisenberg d hV t A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (heisenberg d hV t) A

theorem inner_heisenberg (t : ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (φ ψ : ℓ²(X, ℂ)) :
    inner ℂ φ (heisenberg d hV t A ψ) =
      inner ℂ (propagator d hV t φ) (A (propagator d hV t ψ)) := by
  rw [heisenberg_apply_apply, ← LinearIsometryEquiv.inner_map_map (propagator d hV t) φ,
    ← propagator_add, add_neg_cancel, propagator_zero]

@[simp]
theorem heisenberg_zero (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : heisenberg d hV 0 A = A :=
  ContinuousLinearMap.ext fun ψ ↦ by
    rw [heisenberg_apply_apply, neg_zero, propagator_zero, propagator_zero]

/-- **The group law** `τ_{s+t} = τ_s ∘ τ_t`. -/
theorem heisenberg_add (s t : ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    heisenberg d hV (s + t) A = heisenberg d hV s (heisenberg d hV t A) :=
  ContinuousLinearMap.ext fun ψ ↦ by
    simp only [heisenberg_apply_apply, ← propagator_add, neg_add, add_comm t s]

/-- The dynamics of the states is jointly continuous in the time and the state. -/
theorem continuous_propagator_apply {𝓕 : Type*} [TopologicalSpace 𝓕] {f : 𝓕 → ℝ}
    (hf : Continuous f) {y : 𝓕 → ℓ²(X, ℂ)} (hy : Continuous y) :
    Continuous fun p ↦ propagator d hV (f p) (y p) := by
  have h : Continuous (Function.uncurry fun (s : ℝ) (χ : ℓ²(X, ℂ)) ↦ propagator d hV s χ) := by
    refine continuous_prod_of_continuous_lipschitzWith' _ 1 (fun s ↦ ?_) fun χ ↦ ?_
    · refine LipschitzWith.of_dist_le_mul fun φ χ ↦ ?_
      change dist (propagator d hV s φ) (propagator d hV s χ) ≤ _
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, NNReal.coe_one,
        one_mul]
    · exact continuous_propagator d hV χ
  have h1 : Continuous fun p ↦ (f p, y p) := hf.prodMk hy
  exact (h.comp h1).congr fun p ↦ rfl

/-- `τ_t(A) ψ` is continuous in the time. -/
theorem continuous_heisenberg_apply (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) :
    Continuous fun t ↦ heisenberg d hV t A ψ :=
  (continuous_propagator_apply d hV continuous_neg
    (A.continuous.comp (continuous_propagator d hV ψ))).congr fun t ↦
      (heisenberg_apply_apply d hV t A ψ).symm

/-- In the interaction picture: `τ_t(A) = w(t)⁻¹ (e^{i t d} A e^{-i t d}) w(t)`. -/
theorem heisenberg_eq_solution (t : ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) :
    phase d (-t) (propagator d hV t (heisenberg d hV t A ψ)) =
      phaseConj d t A (solution d V ψ t) := by
  rw [heisenberg_apply_apply, ← propagator_add, add_neg_cancel, propagator_zero, phaseConj_apply,
    propagator_apply]

variable {d}

/-! ### The comparison of two evolutions -/

/-- For `φ` in the domain of `d`, the derivative of `U^V(s) U^G(-s) φ`: the unbounded term drops
out. -/
theorem hasDerivAt_propagator_propagator {φ h : ℓ²(X, ℂ)}
    (hh : ∀ x, h x = d x * φ x + G φ x) (s : ℝ) :
    HasDerivAt (fun s ↦ propagator d hV s (propagator d hG (-s) φ))
      (-Complex.I • propagator d hV s ((V - G) (propagator d hG (-s) φ))) s := by
  have h1 : HasDerivAt (fun s ↦ propagator d hG (-s) φ)
      (Complex.I • propagator d hG (-s) h) s := by
    simpa [Function.comp_def] using
      (hasDerivAt_propagator hG hh (-s)).scomp s (hasDerivAt_neg s)
  have h2 : ∀ x, (propagator d hG (-s) h + (V - G) (propagator d hG (-s) φ)) x =
      d x * propagator d hG (-s) φ x + V (propagator d hG (-s) φ) x := fun x ↦ by
    rw [lp.coeFn_add, Pi.add_apply, propagator_apply_of_domain hG hh, sub_apply, lp.coeFn_sub,
      Pi.sub_apply]
    ring
  refine (hasDerivAt_isometry_apply
    (T := fun s ↦ (propagator d hV s : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))
    (fun s x ↦ (propagator d hV s).norm_map x) h1
    ((continuous_propagator d hV _).tendsto s) (hasDerivAt_propagator hV h2 s)).congr_deriv ?_
  change propagator d hV s (Complex.I • propagator d hG (-s) h) + _ = _
  rw [map_smul, map_add, smul_add, neg_smul, ← add_assoc, add_neg_cancel, zero_add]

/-- **The comparison of two evolutions with the same unbounded diagonal term.** Let `V` and `G` be
bounded and self-adjoint and let `‖[V - G, τ^V_s(A)]‖ ≤ c |s|^n` for all `s`. Then
`‖τ^V_t(A) - τ^G_t(A)‖ ≤ c |t|^{n+1} / (n+1)`. No property of `d` is used. -/
theorem norm_heisenberg_sub_le (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {c : ℝ} {n : ℕ}
    (h : ∀ s, ‖⁅V - G, heisenberg d hV s A⁆‖ ≤ c * |s| ^ n) (t : ℝ) :
    ‖heisenberg d hV t A - heisenberg d hG t A‖ ≤ c * (|t| ^ (n + 1) / (n + 1)) := by
  have hC : 0 ≤ c * (|t| ^ (n + 1) / (n + 1)) :=
    mul_nonneg (by simpa using (norm_nonneg _).trans (h 1)) (by positivity)
  -- it is enough to compare the operators evolved back
  have hback : ‖heisenberg d hV t A - heisenberg d hG t A‖ =
      ‖heisenberg d hG (-t) (heisenberg d hV t A) - A‖ := by
    have h1 : heisenberg d hG (-t) (heisenberg d hG t A) = A := by
      rw [← heisenberg_add, neg_add_cancel, heisenberg_zero]
    rw [← norm_heisenberg d hG (-t), map_sub, h1]
  rw [hback]
  refine opNorm_le_of_dense (IsMul.dense_domain d) hC ?_
  rintro φ ⟨φ', hφ⟩ ψ ⟨ψ', hψ⟩
  have hφ' : ∀ x, (φ' + G φ) x = d x * φ x + G φ x := fun x ↦ by
    rw [lp.coeFn_add, Pi.add_apply, hφ x]
  have hψ' : ∀ x, (ψ' + G ψ) x = d x * ψ x + G ψ x := fun x ↦ by
    rw [lp.coeFn_add, Pi.add_apply, hψ x]
  set a : ℝ → ℓ²(X, ℂ) := fun s ↦ propagator d hG (-s) φ
  set b : ℝ → ℓ²(X, ℂ) := fun s ↦ propagator d hG (-s) ψ
  have hderiv : ∀ s, HasDerivAt
      (fun s ↦ inner ℂ (propagator d hV s (a s)) (A (propagator d hV s (b s))))
      (Complex.I * inner ℂ (a s) (⁅V - G, heisenberg d hV s A⁆ (b s))) s := fun s ↦ by
    have h1 := hasDerivAt_propagator_propagator hV hG hφ' s
    have h2 := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_propagator_propagator hV hG hψ' s)
    refine (HasDerivAt.inner ℂ h1 h2).congr_deriv ?_
    change inner ℂ (propagator d hV s (a s)) (A (-Complex.I • propagator d hV s ((V - G) (b s)))) +
      inner ℂ (-Complex.I • propagator d hV s ((V - G) (a s))) (A (propagator d hV s (b s))) = _
    have h3 : inner ℂ ((V - G) (a s)) (heisenberg d hV s A (b s)) =
        inner ℂ (a s) ((V - G) (heisenberg d hV s A (b s))) :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hV.sub hG)) _ _
    have h4 : (⁅V - G, heisenberg d hV s A⁆ : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (b s) =
        (V - G) (heisenberg d hV s A (b s)) - heisenberg d hV s A ((V - G) (b s)) := by
      rw [Ring.lie_def]
      rfl
    rw [map_smul, inner_smul_right, inner_smul_left, ← inner_heisenberg, ← inner_heisenberg, h3,
      h4, inner_sub_right, map_neg, Complex.conj_I]
    ring
  have h1 := norm_sub_le_of_norm_deriv_le_pow hderiv (c := c * (‖φ‖ * ‖ψ‖)) (n := n) (fun s ↦ by
    rw [norm_mul, Complex.norm_I, one_mul]
    have ha : ‖a s‖ = ‖φ‖ := LinearIsometryEquiv.norm_map _ _
    have hb : ‖b s‖ = ‖ψ‖ := LinearIsometryEquiv.norm_map _ _
    calc _ ≤ ‖a s‖ * (‖⁅V - G, heisenberg d hV s A⁆‖ * ‖b s‖) := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ ‖φ‖ * (c * |s| ^ n * ‖ψ‖) := by
          rw [ha, hb]
          have := h s
          gcongr
      _ = _ := by ring) t
  have h2 : inner ℂ φ ((heisenberg d hG (-t) (heisenberg d hV t A) - A) ψ) =
      inner ℂ (propagator d hV t (a t)) (A (propagator d hV t (b t))) -
        inner ℂ (propagator d hV 0 (a 0)) (A (propagator d hV 0 (b 0))) := by
    rw [sub_apply, inner_sub_right, inner_heisenberg, inner_heisenberg]
    simp only [a, b, neg_zero, propagator_zero]
  rw [h2]
  exact h1.trans_eq (by ring)

/-- **A part of the Hamiltonian that commutes with the evolved operator does not act on it.** -/
theorem heisenberg_eq_of_commute {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (h : ∀ s, Commute (V - G) (heisenberg d hV s A)) (t : ℝ) :
    heisenberg d hG t A = heisenberg d hV t A := by
  have h1 := norm_heisenberg_sub_le hV hG A (c := 0) (n := 0) (fun s ↦ by
    rw [Ring.lie_def, (h s).eq, sub_self, norm_zero, zero_mul]) t
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  exact h1.symm

/-- **The operators that commute with an evolved operator.** An operator that commutes with
`e^{i s d} V e^{-i s d}` for all `s` and with `e^{i t d} A e^{-i t d}` commutes with `τ_t(A)`. It
need not commute with `d`. -/
theorem commute_heisenberg {C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hC : ∀ s, Commute C (phaseConj d s V)) {t : ℝ} (hA : Commute C (phaseConj d t A)) :
    Commute C (heisenberg d hV t A) := by
  have hsol : ∀ ψ s, C (solution d V ψ s) = solution d V (C ψ) s := fun ψ ↦ by
    have h : ∀ s, HasDerivAt (fun s ↦ C (solution d V ψ s))
        (field d V s (C (solution d V ψ s))) s := fun s ↦
      ((C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_solution d V ψ s)).congr_deriv (by
          change C (field d V s _) = _
          rw [field_eq_smul_phaseConj, smul_apply, smul_apply, map_smul]
          exact congrArg _ (congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (solution d V ψ s))
            (hC s).eq))
    have h1 := congrFun (eq_solution h)
    simpa only [solution_zero] using h1
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have hinj : Function.Injective fun χ ↦ phase d (-t) (propagator d hV t χ) := fun χ χ' h ↦
    (propagator d hV t).injective <| by
      simpa [phase_phase] using congrArg (phase d t) h
  refine hinj ?_
  change phase d (-t) (propagator d hV t (C (heisenberg d hV t A ψ))) =
    phase d (-t) (propagator d hV t (heisenberg d hV t A (C ψ)))
  have h2 : ∀ χ, phase d (-t) (propagator d hV t χ) = solution d V χ t := fun χ ↦ by
    rw [propagator_apply, phase_phase, neg_add_cancel, phase_zero]
  rw [heisenberg_eq_solution, h2, ← hsol, ← h2, heisenberg_eq_solution, ← hsol]
  exact congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (solution d V ψ t)) hA.eq

/-- **The symmetries of the Hamiltonian**: if `C` commutes with the phases of `d` and with `V`, then
`C A = A' C` implies `C τ_t(A) = τ_t(A') C`. -/
theorem semiconjBy_heisenberg {C A A' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hd : ∀ s, Commute C (phase d s))
    (hC : Commute C V) (hA : SemiconjBy C A A') (t : ℝ) :
    SemiconjBy C (heisenberg d hV t A) (heisenberg d hV t A') := by
  have h1 : ∀ s ψ, C (propagator d hV s ψ) = propagator d hV s (C ψ) := map_propagator hV
    (fun s ψ ↦ congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T ψ) (hd s).eq)
    fun ψ ↦ congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T ψ) hC.eq
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  change C (heisenberg d hV t A ψ) = heisenberg d hV t A' (C ψ)
  rw [heisenberg_apply_apply, heisenberg_apply_apply, h1, ← h1 t]
  exact congrArg _ (congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (propagator d hV t ψ)) hA.eq)

end LGT
