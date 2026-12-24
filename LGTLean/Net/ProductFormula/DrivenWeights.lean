/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AveragedGenerator
import LGTLean.Net.FlowComparison
import LGTLean.Net.ProductFormula.UnboundedOrder

/-!
# Energies and terms with time-dependent coefficients

Let `K(s) = ∑_i f_i(s) E_i + ∑_a β_a(s) T_a` with energies and terms as in `ManyBody.WeightedSteps`
and real coefficients of absolute value at most `1`; the strength of a term is part of its norm, and
that of an energy part of its weight. For bounded energies this file contains the estimates of the
driven evolution that do not contain their bounds:

* `ManyBody.WeightedSteps.scale`: the hypotheses hold for the energies `f_i E_i` and the terms
  `β_a T_a` with the same constants, so that the time-independent theorems apply to the constant
  Hamiltonian of a step;
* `ManyBody.WeightedSteps.mulNormLE_evolution`: the moments `‖w_i^p x‖` grow at most by the factor
  `e^{t ((1 + ε)^p - 1) χ}` along the evolution of `K`, as for a time-independent Hamiltonian;
* `ManyBody.WeightedSteps.seminorm_lie_le`: the commutator of two such sums, in a seminorm that is
  bounded on the brackets. It is the case of one commutator of
  `ManyBody.WeightedSteps.sum_nestedNorm_le`.

*Proof of the growth.* Let `P` be the multiplication by `w^{-p}`. Then `K P = P K'` with
`K' = w^p K w^{-p}`, which is not symmetric but differs from `K` by a bounded operator. The
evolutions satisfy `V P = P V'`, and `V'` grows as the exponential of the norm of `K' - K`
(`ManyBody.IsEvolution.exists_mul_eq`).

These statements mention no gauge theory and belong in QICLean. They are not taken from a source.
-/

open LGT MeasureTheory ProductFormula Set
open scoped lp Nat

noncomputable section

namespace ManyBody

private theorem norm_one_le {A : Type*} [CStarAlgebra A] : ‖(1 : A)‖ ≤ 1 := by
  nontriviality A
  exact CStarRing.norm_one.le

theorem isSelfAdjoint_real_smul {A : Type*} [CStarAlgebra A] {X : A} (hX : IsSelfAdjoint X)
    (r : ℝ) : IsSelfAdjoint (r • X) := (IsSelfAdjoint.all r).smul hX

/-- The evolution from the time `a` on. -/
theorem IsEvolution.shift {A : Type*} [CStarAlgebra A] {K U : ℝ → A} {M : ℝ}
    (hK : AEStronglyMeasurable K volume) (hM : ∀ s, ‖K s‖ ≤ M) (hs : ∀ s, IsSelfAdjoint (K s))
    (hU : IsEvolution K U) (a : ℝ) :
    IsEvolution (fun s ↦ K (a + s)) (fun s ↦ U (a + s) * star (U a)) := by
  simpa only [one_smul, one_mul] using hU.comp_affine hK hM hs a 1

/-- The evolution backwards from the time `a`. -/
theorem IsEvolution.reverse {A : Type*} [CStarAlgebra A] {K U : ℝ → A} {M : ℝ}
    (hK : AEStronglyMeasurable K volume) (hM : ∀ s, ‖K s‖ ≤ M) (hs : ∀ s, IsSelfAdjoint (K s))
    (hU : IsEvolution K U) (a : ℝ) :
    IsEvolution (fun s ↦ -K (a - s)) (fun s ↦ U (a - s) * star (U a)) := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using
    hU.comp_affine hK hM hs a (-1)

/-- The evolution of a constant generator. -/
theorem isEvolution_exp_neg_I_mul {A : Type*} [CStarAlgebra A] (G : A) :
    IsEvolution (fun _ ↦ G) fun t : ℝ ↦ NormedSpace.exp ((-Complex.I * t) • G) := by
  have h1 : (fun t : ℝ ↦ NormedSpace.exp ((-Complex.I * t) • G)) =
      fun t : ℝ ↦ NormedSpace.exp ((-t) • (Complex.I • G)) := funext fun t ↦ by
    rw [← Complex.coe_smul, smul_smul]
    congr 2
    push_cast; ring
  rw [h1]
  exact isEvolution_exp G

/-- **An evolution with a non-symmetric partner.** Let `K` be self-adjoint, `K P = P K'` and
`‖K' - K‖ ≤ β`. Then the evolution `V` of `K` satisfies `V(t) P = P Y` with `‖Y‖ ≤ e^{β t}`,
`t ≥ 0`; `Y` is the evolution of `K'`. -/
theorem IsEvolution.exists_mul_eq {A : Type*} [CStarAlgebra A] {K K' V : ℝ → A} {M M' : ℝ}
    (hK : AEStronglyMeasurable K volume) (hM : ∀ s, ‖K s‖ ≤ M) (hs : ∀ s, IsSelfAdjoint (K s))
    (hV : IsEvolution K V) (hK' : AEStronglyMeasurable K' volume) (hM' : ∀ s, ‖K' s‖ ≤ M') {P : A}
    (hP : ∀ s, K s * P = P * K' s) {β : ℝ} (hβ : ∀ s, ‖K' s - K s‖ ≤ β) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Y, V t * P = P * Y ∧ ‖Y‖ ≤ Real.exp (β * t) := by
  obtain ⟨V', hV'⟩ := exists_isEvolution hK' hM'
  have hu := hV.mem_unitary hK hM hs
  have hl := hV.locallyLipschitz hK hM
  have hl' := hV'.locallyLipschitz hK' hM'
  have hsl := star_isometry.lipschitzWith.locallyLipschitz.comp hl
  have hc := hV.continuous
  have hc' := hV'.continuous
  have hvv : ∀ s X, V s * (star (V s) * X) = X := fun s X ↦ by
    rw [← mul_assoc, (Unitary.mem_iff.mp (hu s)).2, one_mul]
  have hbM : ∀ s X, ‖star (V s) * X‖ = ‖X‖ := fun s X ↦
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu s))
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0)
  refine ⟨V' t, ?_, ?_⟩
  · have h1 := sub_eq_integral_of_ae_hasDerivAt (f := fun s ↦ star (V s) * (P * V' s))
      (g := fun _ ↦ 0) (u := fun _ ↦ 0)
      (hsl.mul_of_normedRing ((LocallyLipschitz.const P).mul_of_normedRing hl'))
      aestronglyMeasurable_const continuous_const (fun _ ↦ by simp) ?_ 0 t
    · rw [intervalIntegral.integral_zero, sub_eq_zero, hV.zero, hV'.zero, star_one, one_mul,
        mul_one] at h1
      have h2 := hvv t (P * V' t)
      rw [h1] at h2
      exact h2
    · filter_upwards [hV.ae_hasDerivAt hK hM, hV'.ae_hasDerivAt hK' hM'] with s h1 h2
      refine (h1.star.fun_mul (h2.const_mul P)).congr_deriv ?_
      rw [star_neg, star_smul, star_mul, (hs s).star_eq, Complex.star_def, Complex.conj_I,
        mul_neg, mul_smul_comm, ← mul_assoc P, ← hP]
      simp only [neg_smul, neg_neg, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_neg,
        add_neg_cancel]
  · have h1 : ∀ r, star (V r) * V' r - 1 =
        ∫ s in (0 : ℝ)..r, -(Complex.I • (star (V s) * ((K' s - K s) * V' s))) := fun r ↦ by
      have h2 := sub_eq_integral_of_ae_hasDerivAt (f := fun s ↦ star (V s) * V' s)
        (g := fun s ↦ -(Complex.I • (star (V s) * ((K' s - K s) * V' s))))
        (u := fun s ↦ β * ‖V' s‖) (hsl.mul_of_normedRing hl')
        (((hc.star.aestronglyMeasurable).mul ((hK'.sub hK).mul
          hc'.aestronglyMeasurable)).const_smul _).neg (by fun_prop) (fun s ↦ ?_) ?_ 0 r
      · rwa [hV.zero, hV'.zero, star_one, one_mul] at h2
      · rw [norm_neg, norm_smul, Complex.norm_I, one_mul, hbM]
        exact (norm_mul_le _ _).trans (by gcongr; exact hβ s)
      · filter_upwards [hV.ae_hasDerivAt hK hM, hV'.ae_hasDerivAt hK' hM'] with s h1 h2
        refine (h1.star.fun_mul h2).congr_deriv ?_
        rw [star_neg, star_smul, star_mul, (hs s).star_eq, Complex.star_def, Complex.conj_I]
        simp only [neg_smul, neg_neg, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_neg, sub_mul,
          mul_sub, smul_sub]
        abel
    refine (le_mul_exp_of_le_const_add_integral (fun s ↦ ‖V' s‖) hc'.norm 1 β t
      zero_le_one hβ0 (fun _ _ ↦ norm_nonneg _) (fun r hr ↦ ?_) t ⟨ht, le_rfl⟩).trans_eq
        (one_mul _)
    have h2 : star (V r) * V' r = 1 +
        ∫ s in (0 : ℝ)..r, -(Complex.I • (star (V s) * ((K' s - K s) * V' s))) := by
      rw [← h1, add_sub_cancel]
    rw [← hbM r, h2, ← intervalIntegral.integral_const_mul]
    refine (norm_add_le _ _).trans (add_le_add (norm_one_le (A := A))
      (intervalIntegral.norm_integral_le_of_norm_le hr.1 (.of_forall fun s _ ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)))
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul, hbM]
    exact (norm_mul_le _ _).trans (by gcongr; exact hβ s)

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {I τ : Type*}

/-! ### Sums with coefficients -/

variable (b) in
/-- The bounded operator `∑_i f_i E_i + ∑_a β_a T_a` on the square-summable functions, for bounded
energies `E_i`. -/
def coeffSum [Fintype I] [Fintype τ] (T : τ → Module.End ℂ M) (E : I → κ → ℝ) (f : I → ℝ)
    (β : τ → ℝ) : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) :=
  ∑ i, f i • extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ)) + ∑ a, β a • extendL2 b (T a)

theorem coeffSum_neg [Fintype I] [Fintype τ] (T : τ → Module.End ℂ M) (E : I → κ → ℝ) (f : I → ℝ)
    (β : τ → ℝ) : coeffSum b T E (fun i ↦ -f i) (fun a ↦ -β a) = -coeffSum b T E f β := by
  simp only [coeffSum, neg_smul, Finset.sum_neg_distrib, neg_add]

theorem extendL2_smul {A : Module.End ℂ M} {C : ℝ} (hA : IsL2Bounded b A C) (z : ℂ) :
    extendL2 b (z • A) = z • extendL2 b A :=
  extendL2_eq_of_toL2 (hA.smul z) fun x ↦ by
    rw [_root_.smul_apply, extendL2_toL2 hA, LinearMap.smul_apply, map_smul]

/-- A bounded function of the configurations as a bounded operator. -/
theorem exists_isL2Bounded_energy {E : κ → ℝ} (hE : ∃ B, ∀ k, |E k| ≤ B) :
    ∃ B, 0 ≤ B ∧ IsL2Bounded b (diagonalEnd b fun k ↦ (E k : ℂ)) B := by
  obtain ⟨B, hB⟩ := hE
  exact ⟨|B|, abs_nonneg B, isL2Bounded_diagonalEnd (abs_nonneg B) fun k ↦ by
    rw [Complex.norm_real]; exact (hB k).trans (le_abs_self _)⟩

theorem isSelfAdjoint_extendL2_energy {E : κ → ℝ} (hE : ∃ B, ∀ k, |E k| ≤ B) :
    IsSelfAdjoint (extendL2 b (diagonalEnd b fun k ↦ (E k : ℂ))) := by
  obtain ⟨B, -, hB⟩ := exists_isL2Bounded_energy (b := b) hE
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
    (isSymmetric_extendL2 hB (basisInner_diagonalEnd _))

namespace WeightedSteps

variable {T : τ → Module.End ℂ M} {c : τ → ℝ} {E w : I → κ → ℝ} {η : I → ℝ} {r : I → Finset τ}
  {rel : τ → τ → Prop} (h : WeightedSteps b T c E w η r rel)
include h

/-- **Energies and terms with coefficients** of absolute value at most `1` satisfy the hypotheses
with the same constants. -/
theorem scale {f : I → ℝ} {β : τ → ℝ} (hf : ∀ i, |f i| ≤ 1) (hβ : ∀ a, |β a| ≤ 1) :
    WeightedSteps b (fun a ↦ (β a : ℂ) • T a) c (fun i k ↦ f i * E i k) w η r rel := by
  have h0 : ∀ a k j, b.repr (((β a : ℂ) • T a) (b k)) j ≠ 0 → b.repr (T a (b k)) j ≠ 0 :=
    fun a k j hj h1 ↦ hj (by
      rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, h1, smul_zero])
  refine ⟨h.nonneg, fun a ↦ ?_, fun a x y ↦ ?_, h.pos, h.two_mul_le, fun i a k j hj ↦ ?_,
    fun i a k j hj ↦ h.weight_step i a k j (h0 a k j hj), fun i a ha k j hj ↦ ?_,
    fun a a' ha ↦ ((h.commute a a' ha).smul_left _).smul_right _, h.notMem⟩
  · refine ((h.bounded a).smul _).mono ?_
    rw [Complex.norm_real]
    exact mul_le_of_le_one_left (h.nonneg a) (hβ a)
  · simp only [LinearMap.smul_apply, map_smul, map_smulₛₗ, h.symm, Complex.conj_ofReal]
  · rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans (h.step i a k j (h0 a k j hj))
  · obtain ⟨h1, h2⟩ := h.eq_of_notMem i a ha k j (h0 a k j hj)
    exact ⟨by rw [h1], h2⟩

theorem isSelfAdjoint_term (a : τ) : IsSelfAdjoint (extendL2 b (T a)) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
    (isSymmetric_extendL2 (h.bounded a) (h.symm a))

variable [Fintype I] [Fintype τ] (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B)
include hEb

theorem isSelfAdjoint_coeffSum (f : I → ℝ) (β : τ → ℝ) : IsSelfAdjoint (coeffSum b T E f β) :=
  .add (isSelfAdjoint_sum _ fun i _ ↦
    isSelfAdjoint_real_smul (isSelfAdjoint_extendL2_energy (hEb i)) (f i))
    (isSelfAdjoint_sum _ fun a _ ↦ isSelfAdjoint_real_smul (h.isSelfAdjoint_term a) (β a))

omit h hEb in
theorem aestronglyMeasurable_coeffSum {f : I → ℝ → ℝ} {β : τ → ℝ → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) volume) (hβ : ∀ a, AEStronglyMeasurable (β a) volume) :
    AEStronglyMeasurable (fun s ↦ coeffSum b T E (fun i ↦ f i s) fun a ↦ β a s) volume :=
  (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hf i).smul_const _).add
    (Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦ (hβ a).smul_const _)

omit h hEb in
variable (b T E) in
theorem exists_norm_coeffSum_le : ∃ C, ∀ (f : I → ℝ) (β : τ → ℝ), (∀ i, |f i| ≤ 1) →
    (∀ a, |β a| ≤ 1) → ‖coeffSum b T E f β‖ ≤ C := by
  refine ⟨∑ i, ‖extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ))‖ + ∑ a, ‖extendL2 b (T a)‖,
    fun f β hf hβ ↦ (norm_add_le _ _).trans (add_le_add (norm_sum_le_of_le _ fun i _ ↦ ?_)
      (norm_sum_le_of_le _ fun a _ ↦ ?_))⟩
  · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hf i)
  · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hβ a)

/-- The parts of the Hamiltonian with coefficients. -/
theorem extendL2_part_scale {K : Type*} [DecidableEq K] (grpD : I → K) (grp : τ → K) {f : I → ℝ}
    {β : τ → ℝ} (hf : ∀ i, |f i| ≤ 1) (hβ : ∀ a, |β a| ≤ 1) (k : K) :
    extendL2 b (part b (fun a ↦ (β a : ℂ) • T a) (fun i k ↦ f i * E i k) grpD grp k) =
      coeffSum b T E (fun i ↦ if grpD i = k then f i else 0)
        fun a ↦ if grp a = k then β a else 0 := by
  have hE' : ∀ i, ∃ B, ∀ k, |f i * E i k| ≤ B := fun i ↦ by
    obtain ⟨B, hB⟩ := hEb i
    refine ⟨B, fun k ↦ ?_⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans (hB k)
  rw [((h.scale hf hβ).isL2Bounded_part grpD grp hE' k).2.2, Finset.sum_filter,
    Fintype.sum_sum_type, add_comm, coeffSum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun a _ ↦ ?_)
  · have h1 : (diagonalEnd b fun k ↦ ((f i * E i k : ℝ) : ℂ)) =
        (f i : ℂ) • diagonalEnd b fun k ↦ (E i k : ℂ) := b.ext fun k ↦ by
      rw [LinearMap.smul_apply, diagonalEnd_basis, diagonalEnd_basis, smul_smul]
      push_cast; rfl
    obtain ⟨B, -, hB⟩ := exists_isL2Bounded_energy (b := b) (hEb i)
    rw [Sum.elim_inr, Sum.elim_inr, h1, extendL2_smul hB, ite_smul, zero_smul, Complex.coe_smul]
    rfl
  · rw [Sum.elim_inl, Sum.elim_inl, extendL2_smul (h.bounded a), ite_smul, zero_smul,
      Complex.coe_smul]
    rfl

theorem sum_extendL2_part_scale {K : Type*} [Fintype K] [DecidableEq K] (grpD : I → K) (grp : τ → K)
    {f : I → ℝ} {β : τ → ℝ} (hf : ∀ i, |f i| ≤ 1) (hβ : ∀ a, |β a| ≤ 1) :
    ∑ k, extendL2 b (part b (fun a ↦ (β a : ℂ) • T a) (fun i k ↦ f i * E i k) grpD grp k) =
      coeffSum b T E f β := by
  simp only [h.extendL2_part_scale hEb grpD grp hf hβ, coeffSum, ite_smul, zero_smul,
    Finset.sum_add_distrib]
  refine congrArg₂ _ (Finset.sum_comm.trans ?_) (Finset.sum_comm.trans ?_) <;> simp

/-! ### The growth of the moments -/

/-- **The moments along the evolution with time-dependent coefficients** of absolute value at most
`1`: `‖w_i^p V(t) z‖ ≤ e^{t ((1 + ε)^p - 1) χ} ‖w_i^p z‖` for `t ≥ 0`, where
`∑_{a ∈ r_i} c_a ≤ χ`. The energies commute with the weight and do not enter. -/
theorem mulNormLE_evolution {ε : ℝ} (hε : 0 ≤ ε) (hwε : ∀ i k, η i ≤ ε * w i k) {p : ℕ}
    {f : I → ℝ → ℝ} {β : τ → ℝ → ℝ} (hfm : ∀ i, AEStronglyMeasurable (f i) volume)
    (hβm : ∀ a, AEStronglyMeasurable (β a) volume) (hf : ∀ i s, |f i s| ≤ 1)
    (hβ : ∀ a s, |β a s| ≤ 1) {V : ℝ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hV : IsEvolution (fun s ↦ coeffSum b T E (fun i ↦ f i s) fun a ↦ β a s) V) {i : I} {χ : ℝ}
    (hχ : ∑ a ∈ r i, c a ≤ χ) {t : ℝ} (ht : 0 ≤ t) {z : ℓ²(κ, ℂ)} {C : ℝ}
    (hz : MulNormLE (fun k ↦ w i k ^ p) C z) :
    MulNormLE (fun k ↦ w i k ^ p) (C * Real.exp (t * (((1 + ε) ^ p - 1) * χ))) (V t z) := by
  classical
  obtain ⟨y, hy, hyC⟩ := hz
  have hq0 : 0 ≤ (1 + ε) ^ p - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
  have hη := h.pos i
  have hw0 : ∀ k, 0 < w i k ^ p := fun k ↦ pow_pos (h.weight_pos i k) p
  set G : Module.End ℂ M := diagonalEnd b fun k ↦ ((w i k ^ p : ℝ) : ℂ) with hG
  set Q : Module.End ℂ M := diagonalEnd b fun k ↦ (((w i k ^ p)⁻¹ : ℝ) : ℂ) with hQ
  have hQn : ∀ k, ‖(((w i k ^ p)⁻¹ : ℝ) : ℂ)‖ ≤ ((2 * η i) ^ p)⁻¹ := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hw0 k).le)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (h.two_mul_le i k) p)
  have hQ0 : 0 ≤ ((2 * η i) ^ p)⁻¹ := by positivity
  have hQb : IsL2Bounded b Q ((2 * η i) ^ p)⁻¹ := isL2Bounded_diagonalEnd hQ0 hQn
  have hQG : Q * G = 1 := by
    rw [(commute_diagonalEnd _ _ : Commute Q G).eq]
    exact diagonalEnd_mul_inv fun k ↦ (hw0 k).ne'
  -- the conjugated terms
  let q : τ → ℝ := fun a ↦ if a ∈ r i then ((1 + ε) ^ p - 1) * c a else 0
  have hq : ∀ a, 0 ≤ q a := fun a ↦ by
    simp only [q]; split_ifs
    exacts [mul_nonneg hq0 (h.nonneg a), le_rfl]
  have hD : ∀ a, IsL2Bounded b (G * T a * Q - T a) (q a) := fun a ↦ by
    have h1 := h.isL2Bounded_conj_part hε hwε ∅ {a} i p
    simp only [Finset.sum_empty, zero_add, Finset.sum_singleton] at h1
    refine h1.mono (le_of_eq ?_)
    by_cases ha : a ∈ r i <;> simp [q, ha, Finset.filter_singleton]
  have hB : ∀ a, IsL2Bounded b (G * T a * Q) (q a + c a) := fun a ↦ by
    have := (hD a).add (h.bounded a); rwa [sub_add_cancel] at this
  have hBD : ∀ a, extendL2 b (G * T a * Q) - extendL2 b (T a) = extendL2 b (G * T a * Q - T a) :=
    fun a ↦ (extendL2_eq_of_toL2 (hD a) fun z ↦ by
      rw [_root_.sub_apply, extendL2_toL2 (hB a), extendL2_toL2 (h.bounded a),
        LinearMap.sub_apply, map_sub]).symm
  set P := extendL2 b Q with hP
  have hPx : ∀ (z : ℓ²(κ, ℂ)) k, P z k = ((w i k ^ p)⁻¹ : ℝ) * z k := fun z k ↦
    extendL2_diagonalEnd_apply hQ0 hQn z k
  have hTP : ∀ a, extendL2 b (T a) * P = P * extendL2 b (G * T a * Q) := fun a ↦ by
    rw [hP, ← extendL2_mul hQ0 hQb (hB a), ← extendL2_mul (h.nonneg a) (h.bounded a) hQb,
      mul_assoc G, ← mul_assoc Q, hQG, one_mul]
  have hEP : ∀ j, extendL2 b (diagonalEnd b fun k ↦ (E j k : ℂ)) * P =
      P * extendL2 b (diagonalEnd b fun k ↦ (E j k : ℂ)) := fun j ↦ by
    obtain ⟨B, hB0, hB⟩ := exists_isL2Bounded_energy (b := b) (hEb j)
    rw [hP, ← extendL2_mul hQ0 hQb hB, ← extendL2_mul hB0 hB hQb,
      (commute_diagonalEnd _ _ : Commute _ Q).eq]
  obtain ⟨M₁, hM₁⟩ := exists_norm_coeffSum_le b T E
  obtain ⟨M₂, hM₂⟩ := exists_norm_coeffSum_le b (fun a ↦ G * T a * Q) E
  obtain ⟨Y, hY, hYn⟩ := hV.exists_mul_eq (aestronglyMeasurable_coeffSum hfm hβm)
    (fun s ↦ hM₁ _ _ (hf · s) (hβ · s)) (fun s ↦ h.isSelfAdjoint_coeffSum hEb _ _)
    (K' := fun s ↦ coeffSum b (fun a ↦ G * T a * Q) E (fun i ↦ f i s) fun a ↦ β a s)
    (aestronglyMeasurable_coeffSum hfm hβm) (fun s ↦ hM₂ _ _ (hf · s) (hβ · s)) (P := P)
    (fun s ↦ by
      simp only [coeffSum, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm, hTP, hEP])
    (β := ((1 + ε) ^ p - 1) * χ) (fun s ↦ by
      rw [coeffSum, coeffSum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      simp only [← smul_sub, hBD]
      calc _ ≤ ∑ a, q a := norm_sum_le_of_le _ fun a _ ↦ by
            rw [norm_smul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hβ a s)).trans
              (norm_extendL2_le (hq a) (hD a))
        _ = ((1 + ε) ^ p - 1) * ∑ a ∈ r i, c a := by
            simp only [q, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hχ hq0) ht
  have hzy : z = P y := lp.ext (funext fun k ↦ by
    rw [hPx, hy, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hw0 k).ne',
      Complex.ofReal_one, one_mul])
  have h6 : V t z = P (Y y) := by rw [hzy]; exact DFunLike.congr_fun hY y
  refine ⟨Y y, fun k ↦ ?_, (Y.le_of_opNorm_le hYn y).trans ?_⟩
  · rw [h6, hPx, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hw0 k).ne',
      Complex.ofReal_one, one_mul]
  · rw [mul_comm C, mul_comm t]
    exact mul_le_mul_of_nonneg_left hyC (Real.exp_pos _).le

/-! ### One commutator -/

omit h [Fintype I] [Fintype τ] hEb in
/-- The relation of being near grows with the number of steps. -/
theorem _root_.ProductFormula.Near.mono {p q : ℕ} (hpq : p ≤ q) {a a' : τ} (ha : Near rel p a a') :
    Near rel q a a' := by
  induction q, hpq using Nat.le_induction with
  | base => exact ha
  | succ q _ ih => exact .inl ih

variable [DecidableRel rel] [∀ a i, Decidable (a ∈ r i)] {g : ℝ} {μ : I → ℝ} {δ : τ → ℝ} {p : ℕ}

/-- **The commutator of two sums with coefficients.** Let the seminorm `ν` be bounded on the
brackets as in `ManyBody.WeightedSteps.sum_nestedNorm_le`. If the coefficients are at most `1` in
the first sum and at most `q` in the second, then `ν` of the commutator is at most
`q ∑_a M_a 2 c_a 2 (2 g + δ_a)`. -/
theorem seminorm_lie_le (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hp1 : 1 ≤ p) (hμ : ∀ i, 0 < μ i)
    (hδ : ∀ a a', Near rel p a a' → ∑ i with a' ∈ r i, 3 * μ i ≤ δ a)
    {ν : Seminorm ℝ (ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ))} {m : τ → ℝ} (hm : ∀ a, 0 ≤ m a)
    (hν : ∀ (a : τ) (e : ProductFormula.Bracket τ I) (d : τ → I → ℝ), (∀ a i, 0 ≤ d a i) →
      (∀ a' ∈ e.letters, Near rel p a a' ∧ ∀ i, d a' i = if a' ∈ r i then 3 * μ i else 0) →
      e.word.length ≤ p → ν (e.eval (fun a ↦ (-Complex.I) • extendL2 b (T a)) fun i ↦
        (-Complex.I) • extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ))) ≤
          m a * e.bound (fun a ↦ 2 * c a) d) {f f' : I → ℝ} {β β' : τ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ i, |f i| ≤ 1) (hβ : ∀ a, |β a| ≤ 1) (hf' : ∀ i, |f' i| ≤ q) (hβ' : ∀ a, |β' a| ≤ q) :
    ν ⁅coeffSum b T E f β, coeffSum b T E f' β'⁆ ≤
      q * ∑ a, m a * (2 * c a * (2 * (2 * g + δ a))) := by
  have key := h.sum_nestedNorm_le (p := 1) (ν := ν) hEb hg le_rfl hμ
    (fun a a' ha ↦ hδ a a' (ha.mono hp1)) hm fun a e d hd0 hd he ↦
      hν a e d hd0 (fun a' ha' ↦ ⟨(hd a' ha').1.mono hp1, (hd a' ha').2⟩) (he.trans hp1)
  simp only [nestedNorm, one_mul, pow_one, Nat.factorial_one, Nat.cast_one] at key
  set e : τ ⊕ I → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := Sum.elim (fun a ↦ extendL2 b (T a))
    fun i ↦ extendL2 b (diagonalEnd b fun j ↦ (E i j : ℂ)) with he
  have hsum : ∀ f β, coeffSum b T E f β = ∑ y, Sum.elim β f y • e y := fun f β ↦ by
    rw [Fintype.sum_sum_type, coeffSum, add_comm]; rfl
  have hlie : ∀ y y', ⁅(-Complex.I) • e y, (-Complex.I) • e y'⁆ = -⁅e y, e y'⁆ := fun y y' ↦ by
    simp only [Ring.lie_def, smul_mul_smul_comm, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
    abel
  simp only [hlie] at key
  have hexp : ⁅coeffSum b T E f β, coeffSum b T E f' β'⁆ =
      ∑ y', ∑ y, (Sum.elim β f y * Sum.elim β' f' y') • ⁅e y, e y'⁆ := by
    simp only [hsum, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_sub,
      Finset.sum_sub_distrib]
    refine congrArg₂ _ rfl ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ by rw [mul_comm]
  rw [hexp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left key hq)
  simp only [Finset.mul_sum]
  refine (Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans
    (Finset.sum_le_sum fun y' _ ↦ (Finset.le_sum_of_subadditive ν (map_zero ν).le
      (map_add_le_add ν) _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_))
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (map_neg_eq_map ν ⁅e y, e y'⁆).ge hq)
  refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg ν _)
  have h1 : |Sum.elim β f y| ≤ 1 := by rcases y with a | i; exacts [hβ a, hf i]
  have h2 : |Sum.elim β' f' y'| ≤ q := by rcases y' with a | i; exacts [hβ' a, hf' i]
  exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul q)

end WeightedSteps

end ManyBody

end
