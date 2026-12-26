/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CenteredPrimitive
import LGTLean.Net.FlowComparison
import LGTLean.Net.ProductFormula.InterlacedSteps
import Mathlib.MeasureTheory.Function.Floor

/-!
# Steps interlaced with a symmetry transformation as a periodic drive

Let `𝒰` be one step of an evolution, over the time `τ`, and let a fixed symmetry transformation `β`,
an endomorphism of the C*-algebra, act after every step. For `β(X) = R* X R` with a unitary `R` this
is the circuit `(R 𝒰)^k`. In the Heisenberg picture one step is
```
Φ(X) = 𝒰* β(X) 𝒰.
```
The generator that is transformed by `β` after every step,
```
K(t) = β^k(h(t))    for k τ ≤ t < (k + 1) τ,
```
where `𝒰` is the evolution of the generator `h` of period `τ`, has the property
`K(t + τ) = β(K(t))`, and its evolution `U_K` satisfies `U_K(t + τ) = β(U_K(t)) U_K(τ)`. Hence
(`ManyBody.IsEvolution.iterate_conj_of_twisted`, `ManyBody.iterate_step_eq`)
```
Φ^k(X) = U_K(k τ)* β^k(X) U_K(k τ),
```
without an error. If `β^M` leaves the values of `h` invariant, `K` has the period `M τ`: it is a
periodic drive (`ManyBody.PeriodicFunction.interlaced`).

The generator `h` is bounded and strongly measurable. A constant `h` gives `𝒰 = e^{-iτH}`; a
piecewise constant one gives a product `𝒰 = e^{-iτX_{m-1}} ⋯ e^{-iτX_0}`
(`ManyBody.IsEvolution.stages_apply`), so that a step may be a product formula of any order, whose
error is then a part of `𝒰` and not an additional term.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.PeriodicFunction.interlaced` — the generator `K`.
* `ManyBody.PeriodicFunction.stages` — a piecewise constant generator.

## Main results

* `ManyBody.IsEvolution.eq_of_eqOn` — the evolution up to the time `τ` depends on the generator up
  to that time only.
* `ManyBody.IsEvolution.add_of_twisted`, `ManyBody.IsEvolution.iterate_conj_of_twisted`.
* `ManyBody.iterate_step_eq` — steps interlaced with `β` as the evolution of `K`.
* `ManyBody.IsEvolution.stages_apply` — products of exponentials.
-/

open MeasureTheory Set NormedSpace

namespace ManyBody

variable {A : Type*} [CStarAlgebra A]

/-! ### Dependence of the evolution on the generator -/

section Evolution

variable {K K' U U' : ℝ → A} {M M' : ℝ}

/-- **The evolution up to the time `τ` depends on the generator up to this time only.** -/
theorem IsEvolution.eq_of_eqOn (hK : AEStronglyMeasurable K volume) (hM : ∀ t, ‖K t‖ ≤ M)
    (hK' : AEStronglyMeasurable K' volume) (hM' : ∀ t, ‖K' t‖ ≤ M')
    (hs : ∀ t, IsSelfAdjoint (K t)) (hs' : ∀ t, IsSelfAdjoint (K' t)) (hU : IsEvolution K U)
    (hU' : IsEvolution K' U') {τ : ℝ} (hτ : 0 ≤ τ) (h : ∀ t, 0 ≤ t → t < τ → K t = K' t) :
    U τ = U' τ := by
  have hu := hU.mem_unitary hK hM hs
  have hu' := hU'.mem_unitary hK' hM' hs'
  have hcU := hU.continuous
  have hcU' := hU'.continuous
  set g : ℝ → A := fun t ↦ Complex.I • (star (U t) * (K t - K' t) * U' t) with hg
  have h1 : ∀ᵐ t, HasDerivAt (fun t ↦ star (U t) * U' t) (g t) t := by
    filter_upwards [hU.ae_hasDerivAt hK hM, hU'.ae_hasDerivAt hK' hM'] with t h1 h2
    refine (h1.star.mul h2).congr_deriv ?_
    rw [star_neg, star_smul, star_mul, (hs t).star_eq, Complex.star_def, Complex.conj_I, neg_smul,
      neg_neg, hg]
    simp only [smul_mul_assoc, mul_neg, mul_smul_comm, ← smul_neg, ← smul_add]
    congr 1
    noncomm_ring
  have h2 := sub_eq_integral_of_ae_hasDerivAt (g := g) (u := fun _ ↦ M + M')
    ((star_isometry.lipschitzWith.locallyLipschitz.comp
      (hU.locallyLipschitz hK hM)).mul_of_normedRing (hU'.locallyLipschitz hK' hM'))
    (((hcU.star.aestronglyMeasurable.mul (hK.sub hK')).mul
      hcU'.aestronglyMeasurable).const_smul _) continuous_const (fun t ↦ by
      rw [hg, norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ (hu' t),
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu t))]
      exact (norm_sub_le _ _).trans (add_le_add (hM t) (hM' t))) h1 0 τ
  have h3 : ∫ t in (0 : ℝ)..τ, g t = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [Measure.ae_ne volume τ] with t ht1 ht2
    rw [uIoc_of_le hτ] at ht2
    rw [hg]
    simp only [h t ht2.1.le (lt_of_le_of_ne ht2.2 ht1), sub_self, mul_zero, zero_mul, smul_zero]
  rw [h3, Function.comp_apply, Function.comp_apply, hU.zero, hU'.zero, star_one, one_mul,
    sub_eq_zero] at h2
  calc U τ = U τ * (star (U τ) * U' τ) := by rw [h2, mul_one]
    _ = U' τ := by rw [← mul_assoc, (Unitary.mem_iff.mp (hu τ)).2, one_mul]

/-- **A homomorphism maps evolutions to evolutions.** -/
theorem IsEvolution.map {B : Type*} [CStarAlgebra B] (hK : AEStronglyMeasurable K volume)
    (hM : ∀ t, ‖K t‖ ≤ M) (hU : IsEvolution K U) (β : A →⋆ₐ[ℂ] B) :
    IsEvolution (fun t ↦ β (K t)) (fun t ↦ β (U t)) := by
  have hc := hU.continuous
  have hβ : Continuous β := AddMonoidHomClass.continuous_of_bound β 1 fun X ↦
    (NonUnitalStarAlgHom.norm_apply_le β X).trans_eq (one_mul _).symm
  refine ⟨hβ.comp hc, fun t ↦ ?_⟩
  have h1 : IntervalIntegrable (fun s ↦ K s * U s) volume 0 t :=
    intervalIntegrable_of_norm_le (hK.mul hc.aestronglyMeasurable)
      (u := fun s ↦ M * ‖U s‖) (by fun_prop) (fun s ↦ (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hM s) (norm_nonneg _))) 0 t
  rw [hU.integral_eq t, map_sub, map_one, map_smul, PeriodicFunction.map_intervalIntegral β h1]
  simp only [map_mul]

variable (hK : AEStronglyMeasurable K volume) (hM : ∀ t, ‖K t‖ ≤ M)
  (hs : ∀ t, IsSelfAdjoint (K t)) (hU : IsEvolution K U) {β : A →⋆ₐ[ℂ] A} {τ : ℝ}
  (hβ : ∀ t, K (t + τ) = β (K t))
include hK hM hs hU hβ

/-- **A generator that is transformed by `β` after the time `τ`**: `U(t + τ) = β(U(t)) U(τ)`. -/
theorem IsEvolution.add_of_twisted (t : ℝ) : U (t + τ) = β (U t) * U τ := by
  have hu := hU.mem_unitary hK hM hs τ
  have h1 := hU.comp_affine hK hM hs τ 1
  have h2 : (fun s ↦ (1 : ℝ) • K (τ + 1 * s)) = fun s ↦ β (K s) := funext fun s ↦ by
    rw [one_smul, one_mul, add_comm, hβ]
  rw [h2] at h1
  have hβc : Continuous β := AddMonoidHomClass.continuous_of_bound β 1 fun X ↦
    (NonUnitalStarAlgHom.norm_apply_le β X).trans_eq (one_mul _).symm
  have h3 := congrFun (h1.unique (hβc.comp_aestronglyMeasurable hK)
    (fun s ↦ (NonUnitalStarAlgHom.norm_apply_le β _).trans (hM s)) (fun s ↦ (hs s).map β)
    (hU.map hK hM β)) t
  simp only [one_mul] at h3
  rw [← h3, mul_assoc, (Unitary.mem_iff.mp hu).1, mul_one, add_comm]

/-- **The iterated step `Φ(X) = U(τ)* β(X) U(τ)`** is `Φ^k(X) = U(k τ)* β^k(X) U(k τ)`. -/
theorem IsEvolution.iterate_conj_of_twisted (X : A) (k : ℕ) :
    (fun X ↦ star (U τ) * β X * U τ)^[k] X = star (U (k * τ)) * (β ^ k) X * U (k * τ) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, hU.zero, star_one, one_mul, mul_one,
      pow_zero]
    rfl
  | succ k ih =>
    have h1 : ((k + 1 : ℕ) : ℝ) * τ = k * τ + τ := by push_cast; ring
    have h2 : (β ^ (k + 1)) X = β ((β ^ k) X) := by rw [pow_succ']; rfl
    rw [Function.iterate_succ_apply', ih, h1, hU.add_of_twisted hK hM hs hβ, h2, map_mul, map_mul,
      map_star, star_mul]
    simp only [mul_assoc]

end Evolution

/-! ### The interlaced generator -/

namespace PeriodicFunction

section Interlaced

variable {τ : ℝ} (hτ : 0 < τ) (M : ℕ) (β : A →⋆ₐ[ℂ] A) (h : PeriodicFunction τ A)

/-- The power of `β` that acts at the time `t`. -/
private noncomputable def stepIndex (τ : ℝ) (M : ℕ) (t : ℝ) : ℕ := (⌊t / τ⌋ % (M : ℤ)).toNat

private theorem aestronglyMeasurable_interlaced :
    AEStronglyMeasurable (fun t ↦ (β ^ stepIndex τ M t) (h t)) volume := by
  have h1 : (⋃ k : ℤ, {t : ℝ | ⌊t / τ⌋ = k}) = univ := by
    ext t
    simp
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← h1, aestronglyMeasurable_iUnion_iff]
  intro k
  have hc : Continuous (β ^ (k % (M : ℤ)).toNat) :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun X ↦
      (NonUnitalStarAlgHom.norm_apply_le (β ^ (k % (M : ℤ)).toNat) X).trans_eq (one_mul _).symm
  refine ((hc.comp_aestronglyMeasurable h.aestronglyMeasurable).restrict).congr ?_
  have hm : MeasurableSet {t : ℝ | ⌊t / τ⌋ = k} :=
    (Int.measurable_floor.comp (measurable_id.div_const τ)) (measurableSet_singleton k)
  filter_upwards [ae_restrict_mem hm] with t ht
  rw [stepIndex, ht]

include hτ in
private theorem interlaced_add_aux (hM : 0 < M) (hper : ∀ t, (β ^ M) (h t) = h t) (t : ℝ) :
    (β ^ stepIndex τ M (t + τ)) (h (t + τ)) = β ((β ^ stepIndex τ M t) (h t)) := by
  have h1 : ⌊(t + τ) / τ⌋ = ⌊t / τ⌋ + 1 := by
    rw [add_div, div_self hτ.ne', Int.floor_add_one]
  have h2 : ∀ j, β ((β ^ j) (h t)) = (β ^ (j + 1)) (h t) := fun j ↦ by rw [pow_succ']; rfl
  rw [h.periodic, h2, stepIndex, stepIndex, h1]
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h3 := Int.emod_nonneg ⌊t / τ⌋ hM'.ne'
  have h4 := Int.emod_lt_of_pos ⌊t / τ⌋ hM'
  rcases eq_or_ne (⌊t / τ⌋ % (M : ℤ) + 1) M with h5 | h5
  · have h6 : (⌊t / τ⌋ + 1) % (M : ℤ) = 0 := by
      rw [← Int.emod_add_emod, h5, Int.emod_self]
    have h7 : (⌊t / τ⌋ % (M : ℤ)).toNat + 1 = M := by lia
    rw [h6, h7, hper]
    rfl
  · have h6 : (⌊t / τ⌋ + 1) % (M : ℤ) = ⌊t / τ⌋ % (M : ℤ) + 1 := by
      rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by lia) (by lia)]
    have h7 : (⌊t / τ⌋ % (M : ℤ) + 1).toNat = (⌊t / τ⌋ % (M : ℤ)).toNat + 1 := by lia
    rw [h6, h7]

/-- **The generator of steps interlaced with `β`**: `K(t) = β^k(h(t))` for `k τ ≤ t < (k + 1) τ`,
`0 ≤ k < M`, continued with the period `M τ`. -/
noncomputable def interlaced :
    PeriodicFunction (M * τ) A :=
  ofFun (fun t ↦ (β ^ stepIndex τ M t) (h t)) (aestronglyMeasurable_interlaced M β h)
    (fun t ↦ by
      have h1 : ⌊(t + M * τ) / τ⌋ = ⌊t / τ⌋ + M := by
        rw [add_div, mul_div_cancel_right₀ _ hτ.ne', Int.floor_add_natCast]
      have h2 : stepIndex τ M (t + M * τ) = stepIndex τ M t := by
        rw [stepIndex, h1, Int.add_emod_right, stepIndex]
      have h3 : h (t + M * τ) = h t := h.periodic.nat_mul M t
      simp only [h2, h3]) ‖h‖
    fun t ↦ (NonUnitalStarAlgHom.norm_apply_le _ _).trans (h.norm_apply_le t)

variable {M} in
theorem interlaced_add (hM : 0 < M) (hper : ∀ t, (β ^ M) (h t) = h t) (t : ℝ) :
    interlaced hτ M β h (t + τ) = β (interlaced hτ M β h t) :=
  interlaced_add_aux hτ M β h hM hper t

theorem interlaced_apply_of_lt {t : ℝ} (h0 : 0 ≤ t) (ht : t < τ) :
    interlaced hτ M β h t = h t := by
  have h1 : ⌊t / τ⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, (div_lt_one hτ).mpr ht⟩
  change (β ^ stepIndex τ M t) (h t) = h t
  rw [stepIndex, h1, Int.zero_emod]
  rfl

theorem norm_interlaced_le : ‖interlaced hτ M β h‖ ≤ ‖h‖ :=
  norm_le (norm_nonneg _) fun t ↦
    (NonUnitalStarAlgHom.norm_apply_le (β ^ stepIndex τ M t) (h t)).trans (h.norm_apply_le t)

/-- The values of the interlaced generator belong to every set that contains the values of `h` and
is preserved by `β`. -/
theorem interlaced_mem {S : Set A} (hS : ∀ X ∈ S, β X ∈ S) (hh : ∀ t, h t ∈ S) (t : ℝ) :
    interlaced hτ M β h t ∈ S := by
  have h1 : ∀ (j : ℕ), ∀ X ∈ S, (β ^ j) X ∈ S := fun j ↦ by
    induction j with
    | zero => exact fun X hX ↦ hX
    | succ j ih =>
      intro X hX
      rw [pow_succ']
      exact hS _ (ih X hX)
  exact h1 _ _ (hh t)

end Interlaced

/-! ### Piecewise constant generators -/

section Stages

variable {τ : ℝ} (hτ : 0 < τ) (m : ℕ) (X : ℕ → A)

/-- **The piecewise constant generator of a product of `m` exponentials**: `m X_j` for
`j τ / m ≤ t < (j + 1) τ / m`, `0 ≤ j < m`, continued with the period `τ`. -/
noncomputable def stages : PeriodicFunction τ A :=
  ofFun (fun t ↦ (m : ℝ) • X (⌊m * t / τ⌋ % (m : ℤ)).toNat)
    (StronglyMeasurable.aestronglyMeasurable (by
      have h1 : Measurable fun t : ℝ ↦ ⌊m * t / τ⌋ := Int.measurable_floor.comp
        ((measurable_const.mul measurable_id).div_const τ)
      exact (StronglyMeasurable.of_discrete
        (f := fun k : ℤ ↦ (m : ℝ) • X (k % (m : ℤ)).toNat)).comp_measurable h1))
    (fun t ↦ by
      have h1 : ⌊m * (t + τ) / τ⌋ = ⌊m * t / τ⌋ + m := by
        rw [mul_add, add_div, mul_div_cancel_right₀ _ hτ.ne', Int.floor_add_natCast]
      simp only [h1, Int.add_emod_right]) (m * ∑ j ∈ Finset.range m, ‖X j‖)
    fun t ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m)]
      rcases m.eq_zero_or_pos with rfl | hm
      · simp
      refine mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j ↦ ‖X j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr ?_)) (Nat.cast_nonneg m)
      have h1 := Int.emod_lt_of_pos ⌊m * t / τ⌋ (by exact_mod_cast hm : (0 : ℤ) < m)
      lia

variable {m}

/-- Every value of the piecewise constant generator is one of the `m X_j`. -/
theorem exists_stages_eq (hm : 0 < m) (t : ℝ) : ∃ j < m, stages hτ m X t = (m : ℝ) • X j := by
  have h1 := Int.emod_lt_of_pos ⌊m * t / τ⌋ (by exact_mod_cast hm : (0 : ℤ) < m)
  exact ⟨_, by lia, rfl⟩

theorem stages_apply_of_mem {j : ℕ} (hj : j < m) {t : ℝ} (h0 : j * τ / m ≤ t)
    (ht : t < (j + 1) * τ / m) : stages hτ m X t = (m : ℝ) • X j := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have h1 : ⌊m * t / τ⌋ = j := by
    rw [Int.floor_eq_iff, le_div_iff₀ hτ, div_lt_iff₀ hτ]
    rw [div_le_iff₀ hm] at h0
    rw [lt_div_iff₀ hm] at ht
    push_cast
    exact ⟨by linarith, by linarith⟩
  change (m : ℝ) • X (⌊m * t / τ⌋ % (m : ℤ)).toNat = _
  rw [h1, Int.emod_eq_of_lt (by lia) (by lia), Int.toNat_natCast]

/-- **Products of exponentials are values of an evolution**: the evolution of the piecewise constant
generator is `U(j τ / m) = e^{-iτX_{j-1}} ⋯ e^{-iτX_0}` for `j ≤ m`; at the time `τ` it is the
product of all `m` factors. -/
theorem _root_.ManyBody.IsEvolution.stages_apply (hX : ∀ j < m, IsSelfAdjoint (X j)) {U : ℝ → A}
    (hU : IsEvolution (stages hτ m X) U) {j : ℕ} (hj : j ≤ m) :
    U (j * τ / m) = stepProd (fun j ↦ exp ((-τ) • (Complex.I • X j))) j := by
  induction j with
  | zero => simp [hU.zero]
  | succ j ih =>
    have hm : 0 < m := (Nat.zero_le j).trans_lt hj
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hs : ∀ t, IsSelfAdjoint (stages hτ m X t) := fun t ↦ by
      obtain ⟨i, hi, h1⟩ := exists_stages_eq hτ X hm t
      rw [h1]
      exact (IsSelfAdjoint.all (m : ℝ)).smul (hX i hi)
    have hK := (stages hτ m X).aestronglyMeasurable
    have hM := (stages hτ m X).norm_apply_le
    set a : ℝ := j * τ / m with ha
    have h1 := hU.comp_affine hK hM hs a (m : ℝ)⁻¹
    have h2 := h1.eq_of_eqOn (M := ‖(m : ℝ)⁻¹‖ * ‖stages hτ m X‖) (τ := τ)
      ((aestronglyMeasurable_comp_affine hK a (m : ℝ)⁻¹).const_smul (m : ℝ)⁻¹)
      (fun s ↦ by
        rw [Pi.smul_apply, norm_smul]
        gcongr
        exact hM _)
      aestronglyMeasurable_const (fun _ ↦ le_rfl)
      (fun s ↦ (IsSelfAdjoint.all (m : ℝ)⁻¹).smul (hs _))
      (fun _ ↦ hX j hj) (isEvolution_exp (X j)) hτ.le fun t h0 ht ↦ by
        rw [Pi.smul_apply, stages_apply_of_mem hτ X hj, smul_smul, inv_mul_cancel₀ hm'.ne',
          one_smul]
        · rw [ha]
          have : 0 ≤ (m : ℝ)⁻¹ * t := by positivity
          linarith
        · have h3 : (j + 1) * τ / m = a + (m : ℝ)⁻¹ * τ := by rw [ha]; ring
          rw [h3]
          gcongr
    have h3 : ((j + 1 : ℕ) : ℝ) * τ / m = a + (m : ℝ)⁻¹ * τ := by rw [ha]; push_cast; ring
    rw [stepProd_succ, ← ih (Nat.le_of_succ_le hj), ← h2, h3, mul_assoc,
      (Unitary.mem_iff.mp (hU.mem_unitary hK hM hs a)).1, mul_one]

end Stages

end PeriodicFunction

/-! ### Steps interlaced with a symmetry -/

/-- **Steps interlaced with a symmetry transformation are the evolution of the interlaced
generator.** For the evolutions `U` of `h` and `W` of `K`, with `Φ(X) = U(τ)* β(X) U(τ)`,
`Φ^k(X) = W(k τ)* β^k(X) W(k τ)`. -/
theorem iterate_step_eq {τ : ℝ} (hτ : 0 < τ) {M : ℕ} (hM : 0 < M) {β : A →⋆ₐ[ℂ] A}
    {h : PeriodicFunction τ A} (hper : ∀ t, (β ^ M) (h t) = h t) (hs : ∀ t, IsSelfAdjoint (h t))
    {U W : ℝ → A} (hU : IsEvolution h U)
    (hW : IsEvolution (PeriodicFunction.interlaced hτ M β h) W) (X : A) (k : ℕ) :
    (fun X ↦ star (U τ) * β X * U τ)^[k] X = star (W (k * τ)) * (β ^ k) X * W (k * τ) := by
  set K := PeriodicFunction.interlaced hτ M β h with hK
  have hKs : ∀ t, IsSelfAdjoint (K t) :=
    PeriodicFunction.interlaced_mem hτ M β h (S := {X | IsSelfAdjoint X})
      (fun X (hX : IsSelfAdjoint X) ↦ hX.map β) hs
  have h1 : U τ = W τ := hU.eq_of_eqOn h.aestronglyMeasurable h.norm_apply_le
    K.aestronglyMeasurable K.norm_apply_le hs hKs hW hτ.le fun t h0 ht ↦
      (PeriodicFunction.interlaced_apply_of_lt hτ M β h h0 ht).symm
  rw [h1]
  exact hW.iterate_conj_of_twisted K.aestronglyMeasurable K.norm_apply_le hKs
    (PeriodicFunction.interlaced_add hτ β h hM hper) X k

end ManyBody
