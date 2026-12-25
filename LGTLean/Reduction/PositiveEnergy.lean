/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyDensity
import LGTLean.Reduction.GroundStateBox
import LGTLean.Reduction.HeisenbergPicture
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The spectral condition for a Hamiltonian that is bounded below

Let `H = d + V` on `ℓ²(X)`, `X` countable, with an arbitrary function `d` and a bounded self-adjoint
operator `V`, and let `E ‖y‖² ≤ ⟨y, H y⟩` for all `y` of finite support. Then `t ↦ ⟨φ, e^{i t (H -
E)} φ⟩` is for every `φ ∈ ℓ²(X)` the Fourier transform of a positive measure on the half line
`[0, ∞)`. This file proves the statement in a form without the measure: if `f` is integrable and

`∫ f(t) e^{i t a} dt ≥ 0` for all `a ≥ 0`, then `∫ f(t) ⟨φ, e^{i t (H - E)} φ⟩ dt ≥ 0`

(`LGT.integral_inner_propagator_nonneg`). In particular the second integral vanishes if the first
one does for all `a ≥ 0`. If `ψ` is an eigenvector of `H` with the eigenvalue `E`, a ground state,
this gives for every bounded operator `A`

`∫ f(t) ⟨ψ, A† τ_t(A) ψ⟩ dt ≥ 0`, `τ_t(A) = e^{i t H} A e^{-i t H}`

(`LGT.integral_inner_heisenberg_nonneg`), which is a property of the state and the dynamics alone
and makes sense in infinite volume.

*The argument.* Mathlib has no spectral theorem for unbounded operators. For the Hamiltonian
`d + 1_S V 1_S` with a finite set `S` of configurations and a state supported in `S` the statement
is that for a Hermitian matrix with eigenvalues at least `E`. The dynamics of `d + 1_S V 1_S`
converges strongly to that of `H` (`LGT.tendsto_propagator_cut_mul_mul_cut`), because the difference
is an integral over the time of `(V - 1_S V 1_S) e^{-i s H} φ`, and the integral over `f` converges
by dominated convergence.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.propagator_apply_of_eigen` — the dynamics of an eigenvector.
* `LGT.tendsto_propagator_cut_mul_mul_cut` — **the dynamics is the limit of its truncations**.
* `LGT.integral_inner_propagator_nonneg`, `LGT.integral_inner_heisenberg_nonneg` — **the spectral
  condition**.
-/

open Filter Topology MeasureTheory
open scoped lp ComplexConjugate ComplexOrder

noncomputable section

namespace LGT

open FluxTail UniformTrotter

variable {X : Type*} {d : X → ℝ} {V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **An eigenvector evolves by a phase.** -/
theorem propagator_apply_of_eigen (hV : IsSelfAdjoint V) {ψ : ℓ²(X, ℂ)} {E : ℝ}
    (h : ∀ x, d x * ψ x + V ψ x = E * ψ x) (t : ℝ) :
    propagator d hV t ψ = Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) • ψ := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) • ψ)
      (-Complex.I • ((E : ℂ) • Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) • ψ)) t := fun t ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ ((-(t * E) : ℝ) : ℂ) * Complex.I)
        (((-(1 * E) : ℝ) : ℂ) * Complex.I) t :=
      (((hasDerivAt_id t).mul_const E).neg.ofReal_comp).mul_const Complex.I
    refine (h2.cexp.smul_const ψ).congr_deriv ?_
    rw [smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have h3 := LGT.eq_propagator (d := d) hV h1 (fun t x ↦ by
    rw [map_smul]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination (-Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I)) * h x) t
  rw [zero_mul, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h3
  exact h3.symm

/-! ### The truncated dynamics -/

theorem tendsto_cut (ψ : ℓ²(X, ℂ)) :
    Tendsto (fun S : Finset X ↦ cut (S : Set X) ψ) atTop (𝓝 ψ) := by
  classical
  refine (lp.hasSum_single (by norm_num) ψ).congr fun S ↦ ?_
  refine lp.ext <| funext fun x ↦ ?_
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hx : x ∈ S
  · rw [cut_apply_of_mem (Finset.mem_coe.2 hx), Finset.sum_eq_single x
      (fun y _ hy ↦ lp.single_apply_ne _ _ _ hy.symm) (fun h ↦ (h hx).elim), lp.single_apply_self]
  · rw [cut_apply_of_notMem (mt Finset.mem_coe.1 hx)]
    exact Finset.sum_eq_zero fun y hy ↦ lp.single_apply_ne _ _ _ fun h ↦ hx (h ▸ hy)

theorem isSelfAdjoint_cut (B : Set X) : IsSelfAdjoint (cut B) :=
  isSelfAdjoint_mulOp _ _ _

theorem isSelfAdjoint_cut_mul_mul_cut (hV : IsSelfAdjoint V) (B : Set X) :
    IsSelfAdjoint (cut B * V * cut B) := by
  have h := hV.conjugate (cut B)
  rwa [(isSelfAdjoint_cut B).star_eq] at h

/-- The truncations of a bounded operator converge strongly. -/
theorem tendsto_cut_mul_mul_cut (V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) :
    Tendsto (fun S : Finset X ↦ (cut (S : Set X) * V * cut (S : Set X)) ψ) atTop (𝓝 (V ψ)) := by
  have h1 : Tendsto (fun S : Finset X ↦ V (cut (S : Set X) ψ)) atTop (𝓝 (V ψ)) :=
    (V.continuous.tendsto _).comp (tendsto_cut ψ)
  have h2 : Tendsto (fun S : Finset X ↦ cut (S : Set X) (V (cut (S : Set X) ψ) - V ψ)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun S ↦ norm_cut_apply_le _ _) ?_
    simpa using (h1.sub_const (V ψ)).norm
  refine (by simpa using h2.add (tendsto_cut (V ψ)) :
    Tendsto (fun S : Finset X ↦ cut (S : Set X) (V (cut (S : Set X) ψ) - V ψ) +
      cut (S : Set X) (V ψ)) atTop (𝓝 (V ψ))).congr fun S ↦ ?_
  rw [map_sub, sub_add_cancel]
  rfl

theorem norm_cut_mul_mul_cut_apply_le (V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (B : Set X) (ψ : ℓ²(X, ℂ)) :
    ‖(cut B * V * cut B) ψ‖ ≤ ‖V‖ * ‖ψ‖ :=
  (norm_cut_apply_le _ _).trans ((V.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_cut_apply_le _ _) (norm_nonneg _)))

/-- **The dynamics is the strong limit of the dynamics with the truncated bounded operators**
`1_S V 1_S`, `S` a finite set of configurations. The diagonal term is not truncated and not
restricted. -/
theorem tendsto_propagator_cut_mul_mul_cut [Countable X] (hV : IsSelfAdjoint V) (t : ℝ)
    (ψ : ℓ²(X, ℂ)) :
    Tendsto (fun S : Finset X ↦ propagator d (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) t ψ)
      atTop (𝓝 (propagator d hV t ψ)) := by
  -- it is enough to consider the states in the domain
  have hcl : IsClosed {ψ : ℓ²(X, ℂ) | Tendsto (fun S : Finset X ↦
      propagator d (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) t ψ) atTop
        (𝓝 (propagator d hV t ψ))} := by
    refine Equicontinuous.isClosed_setOfPred_tendsto ?_ (propagator d hV t).continuous
    refine UniformEquicontinuous.equicontinuous ?_
    exact LipschitzWith.uniformEquicontinuous _ 1 fun S ↦
      (propagator d (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) t).lipschitzWith
  refine hcl.closure_subset_iff.2 ?_ (IsMul.dense_domain d ψ)
  rintro χ ⟨χ', hχ⟩
  -- `χ = U(-t) φ`
  set φ := propagator d hV t χ with hφ
  have hχφ : propagator d hV (-t) φ = χ := by
    rw [hφ, ← propagator_add, neg_add_cancel, propagator_zero]
  have hχ' : ∀ x, (χ' + V χ) x = d x * χ x + V χ x := fun x ↦ by
    rw [lp.coeFn_add, Pi.add_apply, hχ x]
  have hφ' := propagator_apply_of_domain hV hχ' t
  rw [← hφ] at hφ'
  have hint : ∀ S : Finset X, propagator d (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) t χ =
      φ + ∫ s in (0 : ℝ)..t, -Complex.I •
        propagator d (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) s
          ((cut (S : Set X) * V * cut (S : Set X) - V) (propagator d hV (-s) φ)) := fun S ↦ by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ ↦ hasDerivAt_propagator_propagator
        (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) hV hφ' s)
      (((continuous_propagator_apply d _ continuous_id ((ContinuousLinearMap.continuous _).comp
        (continuous_propagator_apply d hV continuous_neg continuous_const))).const_smul
          (-Complex.I)).intervalIntegrable _ _)
    simp only [neg_zero, propagator_zero, hχφ] at h1
    rw [h1, add_sub_cancel]
  change Tendsto _ _ (𝓝 φ)
  simp_rw [hint]
  suffices h : Tendsto (fun S : Finset X ↦ ∫ s in (0 : ℝ)..t, -Complex.I •
      propagator d (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) s
        ((cut (S : Set X) * V * cut (S : Set X) - V) (propagator d hV (-s) φ))) atTop
          (𝓝 (∫ _ in (0 : ℝ)..t, 0)) by
    simpa using h.const_add φ
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ 2 * (‖V‖ * ‖φ‖)) (Eventually.of_forall fun S ↦ ?_) (Eventually.of_forall fun S ↦ ?_)
    intervalIntegrable_const ?_
  · exact ((continuous_propagator_apply d _ continuous_id ((ContinuousLinearMap.continuous _).comp
      (continuous_propagator_apply d hV continuous_neg continuous_const))).const_smul
        (-Complex.I)).aestronglyMeasurable
  · refine ae_of_all _ fun s _ ↦ ?_
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map, sub_apply]
    have h1 := norm_cut_mul_mul_cut_apply_le V (S : Set X) (propagator d hV (-s) φ)
    have h2 := V.le_opNorm (propagator d hV (-s) φ)
    rw [LinearIsometryEquiv.norm_map] at h1 h2
    linarith [norm_sub_le ((cut (S : Set X) * V * cut (S : Set X)) (propagator d hV (-s) φ))
      (V (propagator d hV (-s) φ))]
  · refine ae_of_all _ fun s _ ↦ ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := (tendsto_cut_mul_mul_cut V (propagator d hV (-s) φ)).sub_const
      (V (propagator d hV (-s) φ))
    rw [sub_self, tendsto_zero_iff_norm_tendsto_zero] at h1
    refine h1.congr fun S ↦ ?_
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map, sub_apply]

/-! ### The spectral condition -/

/-- The spectral condition for the truncated Hamiltonian: a Hermitian matrix with eigenvalues at
least `E`. -/
private theorem integral_cut_nonneg (hV : IsSelfAdjoint V) {E : ℝ}
    (hE : ∀ y ∈ trialStates (Set.univ : Set X), E * ‖y‖ ^ 2 ≤ energy d V y) {f : ℝ → ℂ}
    (hf : Integrable f)
    (hf0 : ∀ a : ℝ, 0 ≤ a → 0 ≤ ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I))
    (S : Finset X) (φ : ℓ²(X, ℂ)) :
    0 ≤ ∫ t, f t * (Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) * inner ℂ (cut (S : Set X) φ)
      (propagator d (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) (-t) (cut (S : Set X) φ))) := by
  classical
  set e : S ↪ X := Function.Embedding.subtype _ with he
  have hrange : Set.range e = (S : Set X) := by simp [he]
  set hM := isHermitian_boxMatrix (e := e) (d := d) hV
  set b := hM.eigenvectorBasis
  set v : S → ℓ²(X, ℂ) := fun j ↦ boxIncl e (b j) with hv
  -- the eigenvectors of the matrix are eigenvectors of the truncated Hamiltonian
  have hb : ∀ j, Matrix.toEuclideanLin (boxMatrix e d V) (b j) = (hM.eigenvalues j : ℂ) • b j :=
    fun j ↦ by
      have h := hM.mulVec_eigenvectorBasis j
      refine (WithLp.ofLp_injective 2) ?_
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, h]
      rfl
  have hcut : ∀ w, cut (S : Set X) (boxIncl e w) = boxIncl e w := fun w ↦ by
    refine lp.ext <| funext fun x ↦ ?_
    by_cases hx : x ∈ (S : Set X)
    · rw [cut_apply_of_mem hx]
    · rw [cut_apply_of_notMem hx, boxIncl_apply_of_notMem e w (by rwa [hrange])]
  have hvE : ∀ j x, d x * v j x + (cut (S : Set X) * V * cut (S : Set X)) (v j) x =
      hM.eigenvalues j * v j x := fun j x ↦ by
    change _ + cut (S : Set X) (V (cut (S : Set X) (v j))) x = _
    rw [hv, hcut]
    by_cases hx : x ∈ (S : Set X)
    · rw [cut_apply_of_mem hx]
      obtain ⟨i, rfl⟩ : ∃ i, e i = x := by rwa [← Set.mem_range, hrange]
      have h := congrArg (fun w : EuclideanSpace ℂ S ↦ w i) (hb j)
      change Matrix.toEuclideanLin (boxMatrix e d V) (b j) i = _ at h
      rw [toEuclideanLin_boxMatrix] at h
      rw [boxIncl_apply_self, h]
      rfl
    · rw [cut_apply_of_notMem hx, boxIncl_apply_of_notMem e _ (by rwa [hrange]), mul_zero, mul_zero,
        add_zero]
  have hvo : Orthonormal ℂ v := b.orthonormal.comp_linearIsometry (boxIncl e)
  have hle : ∀ j, E ≤ hM.eigenvalues j := fun j ↦ by
    have h1 := hE (v j) ⟨finite_support_boxIncl e _, Set.subset_univ _⟩
    have h2 := re_inner_boxMatrix (e := e) (d := d) (T := V) (b j)
    rw [hb, inner_smul_right, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 j] at h2
    rw [hvo.1 j] at h1
    change _ = energy d V (v j) at h2
    rw [← h2] at h1
    simpa using h1
  -- the expansion of the state
  set c : S → ℂ := fun j ↦ inner ℂ (b j) (boxRestr e φ) with hc
  have hexp : cut (S : Set X) φ = ∑ j, c j • v j := by
    rw [← hrange, ← boxIncl_boxRestr]
    conv_lhs => rw [← b.sum_repr' (boxRestr e φ)]
    simp only [map_sum, map_smul, hv, hc]
  have hprop : ∀ t, inner ℂ (cut (S : Set X) φ)
      (propagator d (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) (-t) (cut (S : Set X) φ)) =
        ∑ j, ((‖c j‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (((t * hM.eigenvalues j : ℝ) : ℂ) * Complex.I) := fun t ↦ by
    have h1 : propagator d (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) (-t)
        (cut (S : Set X) φ) = ∑ j, (c j * Complex.exp (((t * hM.eigenvalues j : ℝ) : ℂ) *
          Complex.I)) • v j := by
      rw [hexp, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, propagator_apply_of_eigen _ (hvE j), smul_smul, neg_mul, neg_neg]
    rw [h1, hexp, hvo.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow]
  have hcont : ∀ a : ℝ, Continuous fun t : ℝ ↦ Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) :=
    fun a ↦ by fun_prop
  have hint : ∀ a : ℝ, Integrable fun t ↦ f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) :=
    fun a ↦ hf.mul_of_top_left (memLp_top_of_bound (hcont a).aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ (Complex.norm_exp_ofReal_mul_I _).le))
  have h2 : ∀ t, f t * (Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) *
      inner ℂ (cut (S : Set X) φ) (propagator d (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) (-t)
        (cut (S : Set X) φ))) = ∑ j, ((‖c j‖ ^ 2 : ℝ) : ℂ) *
          (f t * Complex.exp (((t * (hM.eigenvalues j - E) : ℝ) : ℂ) * Complex.I)) := fun t ↦ by
    rw [hprop, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h3 : Complex.exp (((t * (hM.eigenvalues j - E) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((t * hM.eigenvalues j : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h3]
    ring
  simp_rw [h2]
  rw [integral_finsetSum _ fun j _ ↦ (hint _).const_mul _]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [integral_const_mul]
  exact mul_nonneg (Complex.zero_le_real.2 (sq_nonneg _)) (hf0 _ (sub_nonneg.2 (hle j)))

/-- **The spectral condition.** Let `E ‖y‖² ≤ ⟨y, (d + V) y⟩` for all `y` of finite support, `d` an
arbitrary function on the countable set `X` and `V` bounded and self-adjoint, and let `f` be
integrable with `∫ f(t) e^{i t a} dt ≥ 0` for all `a ≥ 0`. Then
`∫ f(t) ⟨φ, e^{i t (d + V - E)} φ⟩ dt ≥ 0` for every `φ ∈ ℓ²(X)`. The inequalities between complex
numbers include that the left side is real. -/
theorem integral_inner_propagator_nonneg [Countable X] (hV : IsSelfAdjoint V) {E : ℝ}
    (hE : ∀ y ∈ trialStates (Set.univ : Set X), E * ‖y‖ ^ 2 ≤ energy d V y) {f : ℝ → ℂ}
    (hf : Integrable f)
    (hf0 : ∀ a : ℝ, 0 ≤ a → 0 ≤ ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I))
    (φ : ℓ²(X, ℂ)) :
    0 ≤ ∫ t, f t * (Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) *
      inner ℂ φ (propagator d hV (-t) φ)) := by
  refine ge_of_tendsto (x := atTop) (f := fun S : Finset X ↦ ∫ t, f t *
    (Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) * inner ℂ (cut (S : Set X) φ)
      (propagator d (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) (-t) (cut (S : Set X) φ)))) ?_
    (Eventually.of_forall fun S ↦ integral_cut_nonneg hV hE hf hf0 S φ)
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖ * (‖φ‖ * ‖φ‖))
    (Eventually.of_forall fun S ↦ ?_) (Eventually.of_forall fun S ↦ ae_of_all _ fun t ↦ ?_)
    (hf.norm.mul_const _) (ae_of_all _ fun t ↦ ?_)
  · refine hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
    refine Continuous.mul (by fun_prop) (Continuous.inner continuous_const ?_)
    exact continuous_propagator_apply d _ continuous_neg continuous_const
  · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul (norm_cut_apply_le _ _) (norm_cut_apply_le _ _) (norm_nonneg _) (norm_nonneg _)
  · refine Tendsto.const_mul _ (Tendsto.const_mul _ ((tendsto_cut φ).inner ?_))
    have h1 := tendsto_propagator_cut_mul_mul_cut (d := d) hV (-t) φ
    have h2 : Tendsto (fun S : Finset X ↦
        propagator d (isSelfAdjoint_cut_mul_mul_cut hV (S : Set X)) (-t) (cut (S : Set X) φ - φ))
          atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [LinearIsometryEquiv.norm_map]
      simpa using ((tendsto_cut φ).sub_const φ).norm
    have h3 := h2.add h1
    rw [zero_add] at h3
    refine h3.congr fun S ↦ ?_
    rw [← map_add, sub_add_cancel]

/-- **The spectral condition for a ground state in the Heisenberg picture.** Let `ψ` be an
eigenvector of `d + V` with the eigenvalue `E`, and `E ‖y‖² ≤ ⟨y, (d + V) y⟩` for all `y` of finite
support. If `f` is integrable and `∫ f(t) e^{i t a} dt ≥ 0` for all `a ≥ 0`, then
`∫ f(t) ⟨ψ, A† τ_t(A) ψ⟩ dt ≥ 0` for every bounded operator `A`. -/
theorem integral_inner_heisenberg_nonneg [Countable X] (hV : IsSelfAdjoint V) {E : ℝ}
    (hE : ∀ y ∈ trialStates (Set.univ : Set X), E * ‖y‖ ^ 2 ≤ energy d V y) {ψ : ℓ²(X, ℂ)}
    (hψ : ∀ x, d x * ψ x + V ψ x = E * ψ x) {f : ℝ → ℂ} (hf : Integrable f)
    (hf0 : ∀ a : ℝ, 0 ≤ a → 0 ≤ ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I))
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    0 ≤ ∫ t, f t * inner ℂ ψ ((star A * heisenberg d hV t A) ψ) := by
  refine (integral_inner_propagator_nonneg hV hE hf hf0 (A ψ)).trans_eq
    (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
  change f t * _ = f t * inner ℂ ψ (ContinuousLinearMap.adjoint A (heisenberg d hV t A ψ))
  rw [ContinuousLinearMap.adjoint_inner_right, heisenberg_apply_apply,
    propagator_apply_of_eigen hV hψ, map_smul, map_smul, inner_smul_right]

end LGT
