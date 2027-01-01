/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.LocalMeasure
import LGTLean.Models.TransferMatrix.GroupGaussian
import LGTLean.Net.KernelReflection

/-!
# The loop kernel of a heat semigroup on `SU(N)`

A heat family (`LGT.TransferMatrix.IsHeatFamily`) is a semigroup of probability densities `p_s` on
`SU(N)` with the symmetries of the heat kernel, a second moment of the order `s`, and bounds at the
identity. That the heat kernel of the electric energy of a link is a heat family is not proved in
this file.

The loop kernel `K_s(x, y) = ∫ p_s(x u y⁻¹ u⁻¹) dν(u)` is the weight of a link for the Polyakov
loops `x` and `y` at its ends, with `s = a/T`. It is a kernel with a square root and the integral
one: `K_{s+t}(x, y) = ∫ K_s(x, w) K_t(y, w) dν(w)`
(`LGT.TransferMatrix.IsHeatFamily.loopKernel_add`, `LGT.TransferMatrix.IsHeatFamily.isLinkKernel`).
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]

variable (ν : Measure (specialUnitaryGroup n ℂ))

/-- **A heat family**: densities `p s`, `s > 0`, on `SU(N)` with the properties of the heat kernel
of the electric energy that are used for the order of the Polyakov loops. -/
structure IsHeatFamily (p : ℝ → specialUnitaryGroup n ℂ → ℝ) : Prop where
  continuous : ∀ s, 0 < s → Continuous (p s)
  nonneg : ∀ s, 0 < s → ∀ u, 0 ≤ p s u
  integral_eq_one : ∀ s, 0 < s → ∫ u, p s u ∂ν = 1
  conj : ∀ s, 0 < s → ∀ g u, p s (g * u * g⁻¹) = p s u
  inv : ∀ s, 0 < s → ∀ u, p s u⁻¹ = p s u
  semigroup : ∀ s t, 0 < s → 0 < t → ∀ x, p (s + t) x = ∫ y, p s y * p t (y⁻¹ * x) ∂ν
  /-- The density is largest at the identity. -/
  le_one : ∀ s, 0 < s → ∀ u, p s u ≤ p s 1
  /-- The second moment. -/
  moment : ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → ∫ u, p s u * dist1 u ^ 2 ∂ν ≤ C * s
  /-- The modulus of continuity at the identity. -/
  modulus : ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → s ≤ 1 → ∀ u,
    p s 1 - p s u ≤ C * dist1 u ^ 2 / s * p (s / 2) 1
  /-- The upper bound on the diagonal. -/
  upper : ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → s ≤ 1 → p s 1 * ν.real (groupBall (√s)) ≤ C

/-- **The loop kernel** `K_s(x, y) = ∫ p_s(x u y⁻¹ u⁻¹) dν(u)`. -/
def loopKernel (p : ℝ → specialUnitaryGroup n ℂ → ℝ) (s : ℝ) (x y : specialUnitaryGroup n ℂ) : ℝ :=
  ∫ u, p s (x * u * y⁻¹ * u⁻¹) ∂ν

variable {ν} [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {p : ℝ → specialUnitaryGroup n ℂ → ℝ}

namespace IsHeatFamily

variable (hp : IsHeatFamily ν p) {s : ℝ}

include hp

theorem continuous_integrand (hs : 0 < s) (x y : specialUnitaryGroup n ℂ) :
    Continuous fun u : specialUnitaryGroup n ℂ ↦ p s (x * u * y⁻¹ * u⁻¹) :=
  (hp.continuous s hs).comp
    (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_inv)

theorem continuous_loopKernel (hs : 0 < s) : Continuous (Function.uncurry (loopKernel ν p s)) := by
  have h1 : Continuous (Function.uncurry fun (q : specialUnitaryGroup n ℂ × specialUnitaryGroup n ℂ)
    (u : specialUnitaryGroup n ℂ) ↦
      p s (q.1 * u * q.2⁻¹ * u⁻¹)) :=
    (hp.continuous s hs).comp ((((continuous_fst.comp continuous_fst).mul continuous_snd).mul
      (continuous_snd.comp continuous_fst).inv).mul continuous_snd.inv)
  have h2 := continuous_parametric_integral_of_continuous (μ := ν) h1 isCompact_univ
  simp only [Measure.restrict_univ] at h2
  exact h2

theorem loopKernel_nonneg (hs : 0 < s) (x y : specialUnitaryGroup n ℂ) : 0 ≤ loopKernel ν p s x y :=
  integral_nonneg fun _ ↦ hp.nonneg s hs _

theorem loopKernel_le (hs : 0 < s) (x y : specialUnitaryGroup n ℂ) : loopKernel ν p s x y ≤ p s 1 :=
  by
  have h1 := hp.continuous_integrand hs x y
  calc _ ≤ ∫ _ : specialUnitaryGroup n ℂ, p s 1 ∂ν := integral_mono (integrable_of_continuous_group
    ν h1)
        (integrable_const _) fun u ↦ hp.le_one s hs _
    _ = _ := by simp

omit hp in
/-- The Haar measure is invariant under conjugation. -/
theorem _root_.LGT.TransferMatrix.integral_conj_eq (f : specialUnitaryGroup n ℂ → ℝ) (u :
  specialUnitaryGroup n ℂ) :
    ∫ w, f (u * w * u⁻¹) ∂ν = ∫ w, f w ∂ν := by
  have hright : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
  have h1 := integral_mul_left_eq_self (μ := ν) (fun w ↦ f (w * u⁻¹)) u
  have h2 := integral_mul_right_eq_self (μ := ν) f u⁻¹
  rw [← h2, ← h1]

omit hp in
/-- Integrals of continuous functions on the group can be exchanged. -/
theorem _root_.LGT.TransferMatrix.integral_swap_of_continuous
    {f : specialUnitaryGroup n ℂ → specialUnitaryGroup n ℂ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    ∫ x, ∫ y, f x y ∂ν ∂ν = ∫ y, ∫ x, f x y ∂ν ∂ν := by
  refine integral_integral_swap ?_
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (.of_forall fun q ↦ hC _ (mem_range_self q))

/-- The integral over the common argument of two loop kernels. -/
theorem integral_loop_mul {t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y u v : specialUnitaryGroup n ℂ) :
    ∫ w, p s (x * u * w⁻¹ * u⁻¹) * p t (y * v * w⁻¹ * v⁻¹) ∂ν =
      p (s + t) (x * (u * v⁻¹) * y⁻¹ * (u * v⁻¹)⁻¹) := by
  have hright : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
  have hinv : ν.IsInvInvariant := Orbifold.isInvInvariant_of_compactSpace _
  have e1 := integral_conj_eq (ν := ν)
    (fun a ↦ p s (x * a⁻¹) * p t (a * (u * v⁻¹) * y⁻¹ * (u * v⁻¹)⁻¹)) u
  have e2 := integral_mul_right_eq_self (μ := ν)
    (fun a ↦ p s (x * a⁻¹) * p t (a * (u * v⁻¹) * y⁻¹ * (u * v⁻¹)⁻¹)) x
  have e3 := integral_inv_eq_self
    (fun a ↦ p s (x * (a * x)⁻¹) * p t (a * x * (u * v⁻¹) * y⁻¹ * (u * v⁻¹)⁻¹)) ν
  rw [hp.semigroup s t hs ht]
  calc _ = ∫ w, p s (x * (u * w * u⁻¹)⁻¹) *
        p t (u * w * u⁻¹ * (u * v⁻¹) * y⁻¹ * (u * v⁻¹)⁻¹) ∂ν := by
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        dsimp only
        refine congrArg₂ (· * ·) ?_ ?_
        · apply congrArg (p s)
          group
        · rw [← hp.inv t ht (y * v * w⁻¹ * v⁻¹), ← hp.conj t ht (u * v⁻¹)]
          apply congrArg (p t)
          group
    _ = _ := by
        rw [e1, ← e2, ← e3]
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        dsimp only
        refine congrArg₂ (· * ·) (congrArg (p s) ?_) (congrArg (p t) ?_) <;> group
/-- The mean over two loops is the mean over one. -/
theorem integral_integral_loop (hs : 0 < s) (x y : specialUnitaryGroup n ℂ) :
    ∫ u, ∫ v, p s (x * (u * v⁻¹) * y⁻¹ * (u * v⁻¹)⁻¹) ∂ν ∂ν = loopKernel ν p s x y := by
  have hinv : ν.IsInvInvariant := Orbifold.isInvInvariant_of_compactSpace _
  have h2 : ∀ u : specialUnitaryGroup n ℂ,
      ∫ v, p s (x * (u * v⁻¹) * y⁻¹ * (u * v⁻¹)⁻¹) ∂ν = loopKernel ν p s x y := fun u ↦ by
    have e1 := integral_inv_eq_self (fun v ↦ p s (x * (u * v) * y⁻¹ * (u * v)⁻¹)) ν
    have e2 := integral_mul_left_eq_self (μ := ν) (fun v ↦ p s (x * v * y⁻¹ * v⁻¹)) u
    rw [e1, e2, loopKernel]
  simp only [h2]
  simp

omit hp in
/-- The integral of a product of two integrals. -/
theorem _root_.LGT.TransferMatrix.integral_mul_integral
    {A B : specialUnitaryGroup n ℂ → specialUnitaryGroup n ℂ → ℝ}
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B)) :
    ∫ w, (∫ u, A u w ∂ν) * ∫ v, B v w ∂ν ∂ν = ∫ u, ∫ v, ∫ w, A u w * B v w ∂ν ∂ν ∂ν := by
  have hBi : Continuous fun w ↦ ∫ v, B v w ∂ν := by
    have h1 := continuous_parametric_integral_of_continuous (μ := ν)
      (f := fun w v ↦ B v w) (hB.comp (continuous_snd.prodMk continuous_fst)) isCompact_univ
    simpa only [Measure.restrict_univ] using h1
  have h1 : ∀ w, (∫ u, A u w ∂ν) * ∫ v, B v w ∂ν = ∫ u, A u w * ∫ v, B v w ∂ν ∂ν := fun w ↦
    (integral_mul_const _ _).symm
  have h2 : ∀ u, ∫ v, ∫ w, A u w * B v w ∂ν ∂ν = ∫ w, A u w * ∫ v, B v w ∂ν ∂ν := fun u ↦ by
    rw [integral_swap_of_continuous (ν := ν) (f := fun v w ↦ A u w * B v w)
      ((hA.comp (continuous_const.prodMk continuous_snd)).mul hB)]
    simp only [integral_const_mul]
  simp only [h1, h2]
  exact integral_swap_of_continuous (ν := ν) (f := fun w u ↦ A u w * ∫ v, B v w ∂ν)
    ((hA.comp (continuous_snd.prodMk continuous_fst)).mul (hBi.comp continuous_fst))

theorem continuous_loop_uncurry (hs : 0 < s) (x : specialUnitaryGroup n ℂ) : Continuous
    (Function.uncurry fun u w : specialUnitaryGroup n ℂ ↦ p s (x * u * w⁻¹ * u⁻¹)) :=
  (hp.continuous _ hs).comp
    (((continuous_const.mul continuous_fst).mul continuous_snd.inv).mul continuous_fst.inv)

/-- **The square root of the loop kernel** is the loop kernel at half the time. -/
theorem loopKernel_add {t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : specialUnitaryGroup n ℂ) :
    loopKernel ν p (s + t) x y = ∫ w, loopKernel ν p s x w * loopKernel ν p t y w ∂ν := by
  have h1 := integral_mul_integral (ν := ν) (hp.continuous_loop_uncurry hs x)
    (hp.continuous_loop_uncurry ht y)
  have h2 := hp.integral_integral_loop (add_pos hs ht) x y
  simp only [← hp.integral_loop_mul hs ht] at h2
  exact h2.symm.trans h1.symm

/-- **The loop kernel is a link kernel** in the sense of `LGTLean/Net/KernelReflection.lean`. -/
theorem isLinkKernel (hs : 0 < s) :
    IsLinkKernel ν (loopKernel ν p s) (loopKernel ν p (s / 2)) where
  measurable := (hp.continuous_loopKernel (half_pos hs)).measurable
  bounded := ⟨p (s / 2) 1, fun x u ↦ by
    rw [abs_of_nonneg (hp.loopKernel_nonneg (half_pos hs) x u)]
    exact hp.loopKernel_le (half_pos hs) x u⟩
  factor x y := by
    have h1 := hp.loopKernel_add (half_pos hs) (half_pos hs) x y
    rwa [add_halves] at h1
  nonneg := hp.loopKernel_nonneg hs
  integral_eq_one x := by
    have hright : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
    have hinv : ν.IsInvInvariant := Orbifold.isInvInvariant_of_compactSpace _
    have h1 : Continuous (Function.uncurry fun y u : specialUnitaryGroup n ℂ ↦
        p s (x * u * y⁻¹ * u⁻¹)) := (hp.continuous _ hs).comp
      (((continuous_const.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv)
    simp only [loopKernel]
    rw [integral_swap_of_continuous (ν := ν) h1]
    have h2 : ∀ u : specialUnitaryGroup n ℂ, ∫ y, p s (x * u * y⁻¹ * u⁻¹) ∂ν = 1 := fun u ↦ by
      have e1 := integral_inv_eq_self (fun y ↦ p s (x * u * y * u⁻¹)) ν
      have e2 := integral_conj_eq (ν := ν) (fun a ↦ p s (x * a)) u
      have e3 := integral_mul_left_eq_self (μ := ν) (p s) x
      rw [e1, ← hp.integral_eq_one s hs, ← e3, ← e2]
      simp only [mul_assoc]
    simp only [h2]
    simp

end IsHeatFamily

end LGT.TransferMatrix
