/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.ChargeCommutators
import LGTLean.Net.ProductFormula.Unbounded

/-!
# Growth of the moments of a function of the configurations

Let `V t = e^{-itA}` be a unitary group, `B` bounded and symmetric, and `U` the evolution generated
by `A + B`. If a bounded operator `G` commutes with `V` and `‖[G, B] U(s) x‖ ≤ a + b |s|`, then

`‖G U(t) x‖ ≤ ‖G x‖ + a |t| + b t² / 2`

(`ManyBody.UnitaryFlow.norm_apply_perturb_le`). The operator `A` does not enter.

On the square-summable functions of a set `κ` of configurations, let `V` be the group of a diagonal
operator `ω`, and let `f` be a function that is bounded relative to `ω`. Multiplication by `f` is
bounded on the domain of `ω` with the graph norm (`ManyBody.graphMul`). Let `h` be such a function,
and let `B` be a sum of bounded operators that change `h` by at most `δ`, with total norm `χ` of the
ones that change it. Then

* `‖h U(t) x‖ ≤ ‖h x‖ + δ χ |t| ‖x‖`,
* `‖h² U(t) x‖ ≤ ‖h² x‖ + 2 δ χ |t| ‖h x‖ + ((δ χ t)² + δ² χ |t|) ‖x‖`

(`ManyBody.norm_graphMul_perturb_le`, `ManyBody.norm_graphMul_sq_perturb_le`). For the electric
energies of a lattice gauge theory these are statements about one link, with constants independent
of the size of the lattice. They are proved for the functions `h` cut off at `±L` and hold for `h`
in the limit.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### Growth of the norm of a bounded operator along an evolution -/

section Growth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A curve with `|Re ⟨f, f'⟩| ≤ ‖f‖ (a + b |s|)` satisfies `‖f t‖ ≤ ‖f 0‖ + a |t| + b t² / 2`. -/
theorem norm_le_of_re_inner_deriv_le {f f' : ℝ → E} {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ∀ s, HasDerivAt f (f' s) s)
    (h : ∀ s, |s| ≤ |t| → |(⟪f s, f' s⟫_ℂ).re| ≤ ‖f s‖ * (a + b * |s|)) :
    ‖f t‖ ≤ ‖f 0‖ + a * |t| + b / 2 * |t| ^ 2 := by
  -- the square of the norm along `u ↦ f (u t)`
  have h1 : ∀ u : ℝ, HasDerivAt (fun u ↦ ‖f (u * t)‖ ^ 2)
      (2 * (t * (⟪f (u * t), f' (u * t)⟫_ℂ).re)) u := fun u ↦ by
    have h2 := ((hf (u * t)).inner ℂ (hf (u * t)))
    have h3 := (Complex.reCLM.hasFDerivAt (x := ⟪f (u * t), f (u * t)⟫_ℂ)).comp_hasDerivAt _ h2
    have h4 := HasDerivAt.scomp_of_eq (h := fun u : ℝ ↦ u * t) u h3
      ((hasDerivAt_id u).mul_const t) rfl
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
    · rw [one_mul, smul_eq_mul, ← inner_conj_symm (f' (u * t))]
      simp only [Complex.reCLM_apply, Complex.add_re, Complex.conj_re]
      ring
    · exact (inner_self_eq_norm_sq (𝕜 := ℂ) (f (v * t))).symm
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hpos : ∀ u : ℝ, 0 < ‖f (u * t)‖ ^ 2 + η ^ 2 := fun u ↦ by positivity
  have h2 := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := fun u ↦ √(‖f (u * t)‖ ^ 2 + η ^ 2))
    (f' := fun u ↦ 2 * (t * (⟪f (u * t), f' (u * t)⟫_ℂ).re) / (2 * √(‖f (u * t)‖ ^ 2 + η ^ 2)))
    (B := fun u ↦ √(‖f 0‖ ^ 2 + η ^ 2) + a * |t| * u + b / 2 * |t| ^ 2 * u ^ 2)
    (B' := fun u ↦ |t| * (a + b * |u * t|))
    (fun u _ ↦ (((h1 u).add_const _).sqrt (hpos u).ne').continuousAt.continuousWithinAt)
    (fun u _ ↦ (((h1 u).add_const _).sqrt (hpos u).ne').hasDerivWithinAt) (by simp)
    (by fun_prop) (fun u hu ↦ HasDerivAt.hasDerivWithinAt ?_) ?_ (Set.right_mem_Icc.mpr zero_le_one)
  · simp only [one_mul, mul_one, one_pow] at h2
    calc ‖f t‖ ≤ √(‖f t‖ ^ 2 + η ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
      _ ≤ _ := h2
      _ ≤ (‖f 0‖ + η) + a * |t| + b / 2 * |t| ^ 2 := by
          gcongr
          exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith [norm_nonneg (f 0)])
      _ = _ := by ring
  · rw [abs_mul, abs_of_nonneg hu.1]
    refine ((((hasDerivAt_id u).const_mul (a * |t|)).const_add _).fun_add
      ((hasDerivAt_pow 2 u).const_mul (b / 2 * |t| ^ 2))).congr_deriv ?_
    push_cast
    ring
  · intro u hu
    have hs := Real.sqrt_pos.2 (hpos u)
    have h3 : |u * t| ≤ |t| := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact mul_le_of_le_one_left (abs_nonneg t) hu.2.le
    have h4 := h (u * t) h3
    have h5 : ‖f (u * t)‖ ≤ √(‖f (u * t)‖ ^ 2 + η ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [mul_div_mul_left _ _ two_ne_zero, div_le_iff₀ hs]
    calc t * (⟪f (u * t), f' (u * t)⟫_ℂ).re ≤ |t| * |(⟪f (u * t), f' (u * t)⟫_ℂ).re| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |t| * (‖f (u * t)‖ * (a + b * |u * t|)) := by gcongr
      _ ≤ |t| * (a + b * |u * t|) * √(‖f (u * t)‖ ^ 2 + η ^ 2) := by
          calc _ = |t| * (a + b * |u * t|) * ‖f (u * t)‖ := by ring
            _ ≤ _ := by gcongr

variable [CompleteSpace E] {V : UnitaryFlow E} {B G : E →L[ℂ] E}

/-- **Growth along an evolution.** Let `G` commute with `V t = e^{-itA}`, and let `U` be generated
by `A + B`. If `‖[G, B] U(s) x‖ ≤ a + b |s|` for `|s| ≤ |t|`, then
`‖G U(t) x‖ ≤ ‖G x‖ + a |t| + b t² / 2`. -/
theorem UnitaryFlow.norm_apply_perturb_le (hB : (B : E →ₗ[ℂ] E).IsSymmetric)
    (hG : ∀ t x, G (V t x) = V t (G x)) {x : E} {t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ s, |s| ≤ |t| →
      ‖G (B (V.perturb B hB s x)) - B (G (V.perturb B hB s x))‖ ≤ a + b * |s|) :
    ‖G (V.perturb B hB t x)‖ ≤ ‖G x‖ + a * |t| + b / 2 * |t| ^ 2 := by
  set U := V.perturb B hB
  have h1 : ∀ s, HasDerivAt (fun s ↦ G (V (-s) (U s x)))
      (G (V.interaction (B : E →ₗ[ℂ] E) s (V (-s) (U s x)))) s := fun s ↦
    (G.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (V.hasDerivAt_perturb hB x s)
  have h2 := norm_le_of_re_inner_deriv_le (t := t) ha hb h1 fun s hs ↦ by
    rw [UnitaryFlow.interaction_apply, V.apply_neg_apply, map_smul, hG, hG, inner_smul_right,
      (V _).inner_map_map, (V _).norm_map]
    have h3 : ⟪G (U s x), G (B (U s x))⟫_ℂ = ⟪G (U s x), G (B (U s x)) - B (G (U s x))⟫_ℂ +
        ⟪G (U s x), B (G (U s x))⟫_ℂ := by rw [← inner_add_right, sub_add_cancel]
    have h4 : (-Complex.I * ⟪G (U s x), B (G (U s x))⟫_ℂ).re = 0 := by
      have h5 : (starRingEnd ℂ) ⟪G (U s x), B (G (U s x))⟫_ℂ = ⟪G (U s x), B (G (U s x))⟫_ℂ := by
        rw [inner_conj_symm]
        exact hB _ _
      have h6 := Complex.conj_eq_iff_im.1 h5
      simp [h6]
    rw [ContinuousLinearMap.coe_coe, h3, mul_add, Complex.add_re, h4, add_zero]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h s hs) (norm_nonneg _))
  rwa [hG, (V _).norm_map, UnitaryFlow.map_zero, neg_zero, UnitaryFlow.map_zero] at h2

end Growth

/-! ### Multiplication operators on the square-summable functions -/

section Multiplication

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- The extension of a bounded diagonal operator multiplies the values. -/
theorem extendL2_diagonalEnd_apply {f : κ → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C)
    (x : ℓ²(κ, ℂ)) (k : κ) : extendL2 b (diagonalEnd b f) x k = f k * x k := by
  refine (denseRange_toL2 b).induction_on
    (p := fun x ↦ extendL2 b (diagonalEnd b f) x k = f k * x k) x (isClosed_eq ?_ ?_) fun m ↦ ?_
  · exact (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).continuous.comp (extendL2 b _).continuous
  · exact continuous_const.mul (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).continuous
  · rw [extendL2_toL2 (isL2Bounded_diagonalEnd hC h), toL2_apply, toL2_apply, repr_diagonalEnd]

/-- The generator of a diagonal group multiplies the values by `-i ω`. -/
theorem snd_apply_of_mem_generatorGraph {ω : κ → ℝ} {z : ℓ²(κ, ℂ) × ℓ²(κ, ℂ)}
    (hz : z ∈ (diagonalFlow ω).generatorGraph) (k : κ) : z.2 k = -Complex.I * (ω k * z.1 k) := by
  have h1 := ((lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) ((diagonalFlow ω).mem_generatorGraph.mp hz)
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((-(t * ω k) : ℝ) * Complex.I) * z.1 k)
      (-Complex.I * (ω k * z.1 k)) 0 := by
    have h3 : HasDerivAt (fun t : ℝ ↦ ((-(t * ω k) : ℝ) : ℂ) * Complex.I)
        (-Complex.I * ω k) 0 := by
      have h4 : HasDerivAt (fun t : ℝ ↦ -(t * ω k)) (-(1 * ω k)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (ω k)).fun_neg
      refine (h4.ofReal_comp.mul_const Complex.I).congr_deriv ?_
      push_cast
      ring
    refine (h3.cexp.mul_const (z.1 k)).congr_deriv ?_
    simp
    ring
  exact h1.unique h2

variable (b) in
/-- **Multiplication by a function** `f`, as an operator from the domain of the diagonal operator
`ω` with the graph norm; it is bounded if `f` is bounded relative to `ω`. -/
def graphMul (ω f : κ → ℝ) : (diagonalFlow ω).generatorGraph →L[ℂ] ℓ²(κ, ℂ) :=
  extendL2 b (diagonalEnd b fun k ↦ (f k : ℂ) / (ω k + Complex.I)) ∘L
    (Complex.I • (ContinuousLinearMap.fst ℂ _ _ + ContinuousLinearMap.snd ℂ _ _)) ∘L
      (diagonalFlow ω).generatorGraph.subtypeL

theorem graphMul_apply {ω f : κ → ℝ} {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A)
    (hf : ∀ k, |f k| ≤ α * |ω k| + A) (z : (diagonalFlow ω).generatorGraph) (k : κ) :
    graphMul b ω f z k = f k * z.val.1 k := by
  have h0 : ∀ k, (ω k : ℂ) + Complex.I ≠ 0 := fun k h ↦ by simpa using congrArg Complex.im h
  have h1 : ∀ k, ‖(f k : ℂ) / (ω k + Complex.I)‖ ≤ α + A := fun k ↦ by
    have h2 : |ω k| ≤ ‖(ω k : ℂ) + Complex.I‖ := by
      simpa using Complex.abs_re_le_norm ((ω k : ℂ) + Complex.I)
    have h3 : 1 ≤ ‖(ω k : ℂ) + Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((ω k : ℂ) + Complex.I)
    rw [norm_div, Complex.norm_real, div_le_iff₀ (zero_lt_one.trans_le h3), add_mul]
    exact (hf k).trans (add_le_add (by gcongr) (le_mul_of_one_le_right hA h3))
  change extendL2 b (diagonalEnd b fun k ↦ (f k : ℂ) / (ω k + Complex.I))
    (Complex.I • (z.val.1 + z.val.2)) k = _
  rw [extendL2_diagonalEnd_apply (by positivity) h1, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add,
    Pi.add_apply, snd_apply_of_mem_generatorGraph z.property, smul_eq_mul]
  have h4 : Complex.I * (z.val.1 k + -Complex.I * (ω k * z.val.1 k)) =
      (ω k + Complex.I) * z.val.1 k := by
    linear_combination (-(ω k * z.val.1 k)) * Complex.I_mul_I
  rw [h4, ← mul_assoc, div_mul_cancel₀ _ (h0 k)]

theorem norm_le_norm_of_apply_le {x y : ℓ²(κ, ℂ)} (h : ∀ k, ‖x k‖ ≤ ‖y k‖) : ‖x‖ ≤ ‖y‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) fun s ↦ ?_
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (lp.sum_rpow_le_norm_rpow (by norm_num) y s)
  have := h k
  gcongr

/-- Multiplication by a constant. -/
theorem graphMul_const {ω : κ → ℝ} (c : ℝ) (z : (diagonalFlow ω).generatorGraph) :
    graphMul b ω (fun _ ↦ c) z = (c : ℂ) • z.val.1 := by
  ext k
  rw [graphMul_apply le_rfl (abs_nonneg c) (fun _ ↦ by simp), lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]

/-- Multiplication by a multiple of a function. -/
theorem graphMul_const_mul {ω f : κ → ℝ} {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A)
    (hf : ∀ k, |f k| ≤ α * |ω k| + A) (c : ℝ) (z : (diagonalFlow ω).generatorGraph) :
    graphMul b ω (fun k ↦ c * f k) z = (c : ℂ) • graphMul b ω f z := by
  ext k
  have h1 : ∀ k, |c * f k| ≤ |c| * α * |ω k| + |c| * A := fun k ↦ by
    rw [abs_mul, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hf k) (abs_nonneg c)
  rw [graphMul_apply (by positivity) (by positivity) h1, lp.coeFn_smul, Pi.smul_apply,
    graphMul_apply hα hA hf, smul_eq_mul]
  push_cast
  ring

theorem graphMul_applyGraph {ω f : κ → ℝ} {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A)
    (hf : ∀ k, |f k| ≤ α * |ω k| + A) (r : ℝ) (z : (diagonalFlow ω).generatorGraph) :
    graphMul b ω f ((diagonalFlow ω).applyGraph r z) = diagonalFlow ω r (graphMul b ω f z) := by
  ext k
  rw [graphMul_apply hα hA hf, diagonalFlow_apply, graphMul_apply hα hA hf]
  change (f k : ℂ) * diagonalFlow ω r z.val.1 k = _
  rw [diagonalFlow_apply]
  ring

variable (b) in
/-- The finitely supported vectors are an invariant core of the diagonal operator `ω`. -/
theorem isInvariantCore_diagonalEnd (ω : κ → ℝ) :
    (diagonalFlow ω).IsInvariantCore (toL2 b) (diagonalEnd b fun k ↦ (ω k : ℂ)) :=
  isInvariantCore_diagonalFlow (diagonalEnd_basis fun k ↦ (ω k : ℂ))

/-- On the finitely supported vectors `graphMul` is the diagonal operator. -/
theorem graphMul_toGraph {ω f : κ → ℝ} {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A)
    (hf : ∀ k, |f k| ≤ α * |ω k| + A) {D : Module.End ℂ M}
    (hD : (diagonalFlow ω).IsInvariantCore (toL2 b) D) (m : M) :
    graphMul b ω f (hD.toGraph m) = toL2 b (diagonalEnd b (fun k ↦ (f k : ℂ)) m) := by
  ext k
  rw [graphMul_apply hα hA hf, hD.toGraph_fst, toL2_apply, toL2_apply, repr_diagonalEnd]

/-- A vector is not longer than the vectors that agree with it at every place eventually. -/
theorem norm_le_of_eventually_eq {w : ℓ²(κ, ℂ)} {F : ℕ → ℓ²(κ, ℂ)} {R : ℝ} (hF : ∀ n, ‖F n‖ ≤ R)
    (h : ∀ k, ∀ᶠ n in atTop, F n k = w k) : ‖w‖ ≤ R :=
  lp.norm_le_of_tendsto (F := F) (l := atTop) (Eventually.of_forall hF)
    (tendsto_pi_nhds.2 fun k ↦ tendsto_const_nhds.congr' ((h k).mono fun _ hn ↦ hn.symm))

end Multiplication

/-! ### Moments of a function of the configurations -/

section Moments

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {ω : κ → ℝ}

/-- A function cut off at `±L`. -/
def clampFun (h : κ → ℝ) (L : ℕ) (k : κ) : ℝ := max (-L) (min L (h k))

theorem abs_clampFun_le (h : κ → ℝ) (L : ℕ) (k : κ) : |clampFun h L k| ≤ L := by
  have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [clampFun, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_clampFun_le_abs (h : κ → ℝ) (L : ℕ) (k : κ) : |clampFun h L k| ≤ |h k| := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [clampFun, abs_le]
  refine ⟨le_max_of_le_right (le_min ?_ (neg_abs_le _)), max_le ?_ (min_le_of_right_le
    (le_abs_self _))⟩
  · linarith [abs_nonneg (h k)]
  · linarith [abs_nonneg (h k)]

theorem clampFun_eq {h : κ → ℝ} {L : ℕ} {k : κ} (hL : |h k| ≤ L) : clampFun h L k = h k := by
  rw [abs_le] at hL
  rw [clampFun, min_eq_right hL.2, max_eq_right hL.1]

theorem abs_clampFun_sub_le (h : κ → ℝ) (L : ℕ) (j k : κ) :
    |clampFun h L j - clampFun h L k| ≤ |h j - h k| := by
  rw [clampFun, clampFun]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

/-- **The operator `B₀` changes the function `h` by steps of size `δ` at the rate `χ`**: for every
function `f` that varies at most as `h`, `‖[f, B₀]‖ ≤ δ χ` and `‖[f, [f, B₀]]‖ ≤ δ² χ`. -/
structure HasRate (b : Module.Basis κ ℂ M) (h : κ → ℝ) (B₀ : Module.End ℂ M) (δ χ : ℝ) :
    Prop where
  /-- The commutator with a function that varies at most as `h`. -/
  lie : ∀ f : κ → ℝ, (∀ j k, |f j - f k| ≤ |h j - h k|) →
    IsL2Bounded b ⁅diagonalEnd b fun k ↦ (f k : ℂ), B₀⁆ (δ * χ)
  /-- Two commutators with a function that varies at most as `h`. -/
  lie_lie : ∀ f : κ → ℝ, (∀ j k, |f j - f k| ≤ |h j - h k|) →
    IsL2Bounded b ⁅diagonalEnd b fun k ↦ (f k : ℂ), ⁅diagonalEnd b fun k ↦ (f k : ℂ), B₀⁆⁆
      (δ * (δ * χ))

/-- **The rate of a sum of terms** is the total norm of the terms that change the function. -/
theorem hasRate_sum {τ : Type*} [Fintype τ] {h : κ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    {T : τ → Module.End ℂ M} {c : τ → ℝ} (s : Finset τ) (hT : ∀ a ∈ s, IsStep b h δ (T a))
    (h0 : ∀ a ∈ s, 0 ≤ c a) (hc : ∀ a ∈ s, IsL2Bounded b (T a) (c a))
    (hs : ∀ a ∉ s, ∀ k j, b.repr (T a (b k)) j ≠ 0 → h j = h k) :
    HasRate b h (∑ a, T a) δ (∑ a ∈ s, c a) := by
  have h1 : ∀ f : κ → ℝ, (∀ j k, |f j - f k| ≤ |h j - h k|) →
      ⁅diagonalEnd b fun k ↦ (f k : ℂ), ∑ a, T a⁆ =
        ∑ a ∈ s, ⁅diagonalEnd b fun k ↦ (f k : ℂ), T a⁆ := fun f hf ↦ by
    rw [ProductFormula.lie_finset_sum]
    refine (Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦
      lie_diagonalEnd_eq_zero fun k j hj ↦ ?_).symm
    have h2 := hf j k
    rw [hs a ha k j hj, sub_self, abs_zero] at h2
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
  have h2 : ∀ f : κ → ℝ, (∀ j k, |f j - f k| ≤ |h j - h k|) → ∀ a ∈ s, IsStep b f δ (T a) :=
    fun f hf a ha k j hj ↦ (hf j k).trans (hT a ha k j hj)
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · rw [h1 f hf, Finset.mul_sum]
    exact IsL2Bounded.sum s fun a ha ↦ (h2 f hf a ha).isL2Bounded_lie hδ (h0 a ha) (hc a ha)
  · rw [h1 f hf, ProductFormula.lie_finset_sum, Finset.mul_sum, Finset.mul_sum]
    exact IsL2Bounded.sum s fun a ha ↦ ((h2 f hf a ha).lie _).isL2Bounded_lie hδ
      (mul_nonneg hδ (h0 a ha)) ((h2 f hf a ha).isL2Bounded_lie hδ (h0 a ha) (hc a ha))

variable {B₀ : Module.End ℂ M} {χ β δ : ℝ} {h : κ → ℝ} (hq : HasRate b h B₀ δ χ)
  (hβ : IsL2Bounded b B₀ β) (hδ : 0 ≤ δ)
  {V : UnitaryFlow ℓ²(κ, ℂ)}
  (hV : ∀ (f : κ → ℂ) (C : ℝ), (∀ k, ‖f k‖ ≤ C) → ∀ t x,
    extendL2 b (diagonalEnd b f) (V t x) = V t (extendL2 b (diagonalEnd b f) x))
  (hB : (extendL2 b B₀ : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)).IsSymmetric)

/-- The function `h` cut off at `±L`, as a bounded operator. -/
def clampMul (b : Module.Basis κ ℂ M) (h : κ → ℝ) (L : ℕ) :
    ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := extendL2 b (diagonalEnd b fun k ↦ (clampFun h L k : ℂ))

theorem norm_clampFun_le (h : κ → ℝ) (L : ℕ) (k : κ) : ‖(clampFun h L k : ℂ)‖ ≤ L := by
  rw [Complex.norm_real]; exact abs_clampFun_le h L _

theorem clampMul_apply (L : ℕ) (x : ℓ²(κ, ℂ)) (k : κ) :
    clampMul b h L x k = clampFun h L k * x k :=
  extendL2_diagonalEnd_apply (Nat.cast_nonneg L) (norm_clampFun_le h L) x k

theorem clampMul_toL2 (L : ℕ) (x : M) : clampMul b h L (toL2 b x) =
    toL2 b (diagonalEnd b (fun k ↦ (clampFun h L k : ℂ)) x) :=
  extendL2_toL2 (isL2Bounded_diagonalEnd (Nat.cast_nonneg L) (norm_clampFun_le h L)) x

include hq hβ

theorem norm_clampMul_lie_le (L : ℕ) (y : ℓ²(κ, ℂ)) :
    ‖clampMul b h L (extendL2 b B₀ y) - extendL2 b B₀ (clampMul b h L y)‖ ≤
      δ * χ * ‖y‖ := by
  refine (denseRange_toL2 b).induction_on (p := fun y ↦ ‖clampMul b h L (extendL2 b B₀ y) -
    extendL2 b B₀ (clampMul b h L y)‖ ≤ δ * χ * ‖y‖) y (isClosed_le (by fun_prop) (by fun_prop))
      fun m ↦ ?_
  rw [extendL2_toL2 hβ, clampMul_toL2, clampMul_toL2, extendL2_toL2 hβ, ← map_sub]
  exact hq.lie _ (abs_clampFun_sub_le h L) m

theorem norm_clampMul_sq_lie_le (L : ℕ) (y : ℓ²(κ, ℂ)) :
    ‖(clampMul b h L * clampMul b h L) (extendL2 b B₀ y) -
        extendL2 b B₀ ((clampMul b h L * clampMul b h L) y)‖ ≤
      2 * (δ * χ) * ‖clampMul b h L y‖ + δ * (δ * χ) * ‖y‖ := by
  refine (denseRange_toL2 b).induction_on (p := fun y ↦
    ‖(clampMul b h L * clampMul b h L) (extendL2 b B₀ y) -
        extendL2 b B₀ ((clampMul b h L * clampMul b h L) y)‖ ≤
      2 * (δ * χ) * ‖clampMul b h L y‖ + δ * (δ * χ) * ‖y‖) y
    (isClosed_le (by fun_prop) (by fun_prop)) fun m ↦ ?_
  set g := diagonalEnd b fun k ↦ (clampFun h L k : ℂ) with hg
  simp only [mul_apply_eq_comp]
  rw [extendL2_toL2 hβ, clampMul_toL2, clampMul_toL2, clampMul_toL2, clampMul_toL2,
    extendL2_toL2 hβ, ← map_sub, ← hg]
  have e : g (g (B₀ m)) - B₀ (g (g m)) = (2 : ℂ) • ⁅g, B₀⁆ (g m) + ⁅g, ⁅g, B₀⁆⁆ m := by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, two_smul]
    abel
  rw [e, map_add, map_smul]
  have h1 := hq.lie _ (abs_clampFun_sub_le h L) (g m)
  have h2 := hq.lie_lie _ (abs_clampFun_sub_le h L) m
  refine (norm_add_le _ _).trans (add_le_add ?_ h2)
  rw [norm_smul, Complex.norm_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 zero_le_two

include hV hδ

/-- The first moment of a function grows at most linearly, with the cutoff `L`. -/
theorem norm_clampMul_perturb_le (hχ : 0 ≤ χ) (L : ℕ) (x : ℓ²(κ, ℂ)) (t : ℝ) :
    ‖clampMul b h L (V.perturb (extendL2 b B₀) hB t x)‖ ≤
      ‖clampMul b h L x‖ + δ * χ * |t| * ‖x‖ := by
  have h1 := UnitaryFlow.norm_apply_perturb_le hB (G := clampMul b h L)
    (hV _ L (norm_clampFun_le h L)) (x := x) (t := t) (a := δ * χ * ‖x‖) (b := 0) (by positivity)
    le_rfl fun s _ ↦ by
      have h2 := norm_clampMul_lie_le hq hβ L (V.perturb (extendL2 b B₀) hB s x)
      rwa [(V.perturb _ hB s).norm_map, ← add_zero (δ * χ * ‖x‖), ← zero_mul |s|] at h2
  refine h1.trans_eq ?_
  ring

/-- The second moment of a function grows at most quadratically, with the cutoff `L`. -/
theorem norm_clampMul_sq_perturb_le (hχ : 0 ≤ χ) (L : ℕ) (x : ℓ²(κ, ℂ)) (t : ℝ) :
    ‖(clampMul b h L * clampMul b h L) (V.perturb (extendL2 b B₀) hB t x)‖ ≤
      ‖(clampMul b h L * clampMul b h L) x‖ + 2 * (δ * χ) * |t| * ‖clampMul b h L x‖ +
        ((δ * χ * |t|) ^ 2 + δ * (δ * χ) * |t|) * ‖x‖ := by
  have h1 := UnitaryFlow.norm_apply_perturb_le hB (G := clampMul b h L * clampMul b h L)
    (fun t x ↦ by
      have h3 := hV _ L (norm_clampFun_le h L)
      change clampMul b h L (clampMul b h L (V t x)) = V t (clampMul b h L _)
      exact (congrArg (clampMul b h L) (h3 t x)).trans (h3 t _)) (x := x) (t := t)
    (a := 2 * (δ * χ) * ‖clampMul b h L x‖ + δ * (δ * χ) * ‖x‖)
    (b := 2 * (δ * χ) ^ 2 * ‖x‖) (by positivity) (by positivity) fun s _ ↦ by
      have h2 := norm_clampMul_sq_lie_le hq hβ L (V.perturb (extendL2 b B₀) hB s x)
      rw [(V.perturb _ hB s).norm_map] at h2
      refine h2.trans ?_
      have h3 := norm_clampMul_perturb_le hq hβ hδ hV hB hχ L x s
      calc _ ≤ 2 * (δ * χ) * (‖clampMul b h L x‖ + δ * χ * |s| * ‖x‖) + δ * (δ * χ) * ‖x‖ := by
            gcongr
        _ = _ := by ring
  refine h1.trans_eq ?_
  ring

omit hβ hV hB hδ hq in
/-- The function cut off is not longer than the function. -/
theorem norm_clampMul_le {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A)
    (hh : ∀ k, |h k| ≤ α * |ω k| + A) (L : ℕ) (z : (diagonalFlow ω).generatorGraph) :
    ‖clampMul b h L z.val.1‖ ≤ ‖graphMul b ω (h) z‖ := by
  refine norm_le_norm_of_apply_le fun k ↦ ?_
  rw [clampMul_apply, graphMul_apply hα hA hh, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (abs_clampFun_le_abs h L _) (norm_nonneg _)

omit hβ hV hB hδ hq in
/-- The square of the function cut off is not longer than the square of the function. -/
theorem norm_clampMul_sq_le {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A)
    (hh : ∀ k, |h k ^ 2| ≤ α * |ω k| + A) (L : ℕ) (z : (diagonalFlow ω).generatorGraph) :
    ‖(clampMul b h L * clampMul b h L) z.val.1‖ ≤
      ‖graphMul b ω (fun k ↦ h k ^ 2) z‖ := by
  refine norm_le_norm_of_apply_le fun k ↦ ?_
  rw [mul_apply_eq_comp, clampMul_apply, clampMul_apply, graphMul_apply hα hA hh, ← mul_assoc,
    norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_pow, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_clampFun_le_abs h L _)
    (abs_clampFun_le_abs h L _) (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)

omit hV hB hq hβ hδ in
/-- Diagonal operators commute with the group of a diagonal operator. -/
theorem extendL2_diagonalEnd_diagonalFlow (f : κ → ℂ) (C : ℝ) (hf : ∀ k, ‖f k‖ ≤ C) (t : ℝ)
    (x : ℓ²(κ, ℂ)) : extendL2 b (diagonalEnd b f) (diagonalFlow ω t x) =
      diagonalFlow ω t (extendL2 b (diagonalEnd b f) x) := by
  ext k
  have hf' : ∀ k, ‖f k‖ ≤ |C| := fun k ↦ (hf k).trans (le_abs_self C)
  rw [extendL2_diagonalEnd_apply (abs_nonneg C) hf', diagonalFlow_apply, diagonalFlow_apply,
    extendL2_diagonalEnd_apply (abs_nonneg C) hf']
  ring

omit hV in
/-- **Growth of the first moment of a function.** Let `U` be the evolution generated by `ω + B`, and
let `z` be the vector `e^{iuB} e^{-irω} U(s) x`. Then
`‖h z‖ ≤ ‖h x‖ + δ χ (|s| + |u|) ‖x‖`. -/
theorem norm_graphMul_perturb_le (hχ : 0 ≤ χ) {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A)
    (hh : ∀ k, |h k| ≤ α * |ω k| + A) (x z : (diagonalFlow ω).generatorGraph) (s r u : ℝ)
    (hz : UnitaryFlow.boundedFlow (extendL2 b B₀) hB u z.val.1 =
      diagonalFlow ω r ((diagonalFlow ω).perturb (extendL2 b B₀) hB s x.val.1)) :
    ‖graphMul b ω (h) z‖ ≤
      ‖graphMul b ω (h) x‖ + δ * χ * (|s| + |u|) * ‖x.val.1‖ := by
  refine norm_le_of_eventually_eq (F := fun L ↦ clampMul b h L z.val.1) (fun L ↦ ?_) fun k ↦ ?_
  · set y := (diagonalFlow ω).perturb (extendL2 b B₀) hB s x.val.1 with hy
    have h1 : z.val.1 = (UnitaryFlow.trivialFlow _).perturb (extendL2 b B₀) hB (-u)
        (diagonalFlow ω r y) := by
      change _ = UnitaryFlow.boundedFlow (extendL2 b B₀) hB (-u) _
      rw [← hz, UnitaryFlow.neg_apply_apply]
    have h2 := norm_clampMul_perturb_le (V := UnitaryFlow.trivialFlow _) hq hβ hδ
      (fun _ _ _ _ _ ↦ rfl) hB hχ L (diagonalFlow ω r y) (-u)
    rw [← h1, abs_neg, (diagonalFlow ω r).norm_map, hy, LinearIsometry.norm_map, ← hy] at h2
    have h3 : clampMul b h L (diagonalFlow ω r y) = diagonalFlow ω r (clampMul b h L y) :=
      extendL2_diagonalEnd_diagonalFlow _ L (norm_clampFun_le h L) r y
    rw [h3, LinearIsometry.norm_map] at h2
    have h4 := norm_clampMul_perturb_le hq hβ hδ
      (extendL2_diagonalEnd_diagonalFlow (ω := ω)) hB hχ L x.val.1 s
    have h5 := norm_clampMul_le (b := b) hα hA hh L x
    rw [← hy] at h4
    linarith
  · filter_upwards [eventually_ge_atTop ⌈|h k|⌉₊] with L hL
    rw [clampMul_apply, clampFun_eq (Nat.ceil_le.1 hL), graphMul_apply hα hA hh]

omit hV in
/-- **Growth of the second moment of a function**: for `z = U(s) x`,
`‖h² z‖ ≤ ‖h² x‖ + 2 δ χ |s| ‖h x‖ + ((δ χ s)² + δ² χ |s|) ‖x‖`. -/
theorem norm_graphMul_sq_perturb_le (hχ : 0 ≤ χ) {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A)
    (hh : ∀ k, |h k| ≤ α * |ω k| + A) (hh2 : ∀ k, |h k ^ 2| ≤ α * |ω k| + A)
    (x z : (diagonalFlow ω).generatorGraph) (s : ℝ)
    (hz : z.val.1 = (diagonalFlow ω).perturb (extendL2 b B₀) hB s x.val.1) :
    ‖graphMul b ω (fun k ↦ h k ^ 2) z‖ ≤ ‖graphMul b ω (fun k ↦ h k ^ 2) x‖ +
      2 * (δ * χ) * |s| * ‖graphMul b ω (h) x‖ +
        ((δ * χ * |s|) ^ 2 + δ * (δ * χ) * |s|) * ‖x.val.1‖ := by
  refine norm_le_of_eventually_eq
    (F := fun L ↦ (clampMul b h L * clampMul b h L) z.val.1) (fun L ↦ ?_) fun k ↦ ?_
  · rw [hz]
    refine (norm_clampMul_sq_perturb_le hq hβ hδ extendL2_diagonalEnd_diagonalFlow hB hχ L
      x.val.1 s).trans ?_
    have h1 := norm_clampMul_le (b := b) hα hA hh L x
    have h2 := norm_clampMul_sq_le (b := b) hα hA hh2 L x
    gcongr
  · filter_upwards [eventually_ge_atTop ⌈|h k|⌉₊] with L hL
    rw [mul_apply_eq_comp, clampMul_apply, clampMul_apply, clampFun_eq (Nat.ceil_le.1 hL),
      graphMul_apply hα hA hh2, ← mul_assoc]
    push_cast
    ring

end Moments

end ManyBody

end
